module

public import GaloisObstructionTheory.Hodge.Collision.ArtinianComplexFibers
public import GaloisObstructionTheory.Hodge.Collision.CollisionModuleFibers
public import Mathlib.Algebra.Homology.Linear

@[expose] public section

/-!
# Diagonal and residual projectors on collision cochain complexes

The residue-field isomorphism carries multiplication by the diagonal
idempotent to the chain map retaining just the fibers on the diagonal.
The complementary idempotent retains the fibers on the residual component.
-/

set_option autoImplicit false

namespace HodgeConjecture.CollisionResidues

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

noncomputable section

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

local notation "C" => CollisionAlgebra K L
local notation "Y" => Spec (CommRingCat.of (CollisionAlgebra K L))

attribute [local instance] artinianRing reducedRing affineResidueAlgebra

variable (E : CochainComplex (ModuleCat.{u} (CollisionAlgebra K L)) ℤ)

open Classical in
/-- Keep the fibers on `S` degreewise and extend by zero on the complement. -/
def fiberSelector (S : Set Y) :
    ArtinianComplexFibers.fiberProduct C E ⟶ ArtinianComplexFibers.fiberProduct C E where
  f i := ModuleCat.ofHom (LinearMap.piMap fun y : Y ↦
    if y ∈ S then LinearMap.id (R := C) (M := ↥((Y).residueField y) ⊗[C] E.X i) else 0)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext y
    change (E.d i j).hom.lTensor _ ((if y ∈ S then LinearMap.id else 0) (z y)) =
      (if y ∈ S then LinearMap.id else 0) ((E.d i j).hom.lTensor _ (z y))
    by_cases hy : y ∈ S <;> simp [hy]

open Classical in
theorem fiberSelector_f_apply (S : Set Y) (i : ℤ)
    (z : (ArtinianComplexFibers.fiberProduct C E).X i) (y : Y) :
    (fiberSelector K L E S).f i z y = if y ∈ S then z y else 0 := by
  change (if y ∈ S then LinearMap.id (R := C) else 0) (z y) = _
  by_cases hy : y ∈ S <;> simp [hy]

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- The cochain complex over the collision algebra is the product of its residue fibers. -/
abbrev cochainFiberIso : E ≅ ArtinianComplexFibers.fiberProduct C E :=
  ArtinianComplexFibers.iso C E

open Classical in
private theorem scalar_selector_square (a : C) (S : Set Y)
    (h : ∀ i (m : E.X i) (y : Y), moduleFiberEquiv K L (E.X i) (a • m) y =
      if y ∈ S then moduleFiberEquiv K L (E.X i) m y else 0) :
    (a • 𝟙 E) ≫ (cochainFiberIso K L E).hom =
      (cochainFiberIso K L E).hom ≫ fiberSelector K L E S := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  funext y
  change moduleFiberEquiv K L (E.X i) (a • m) y =
    (fiberSelector K L E S).f i ((cochainFiberIso K L E).hom.f i m) y
  rw [fiberSelector_f_apply]
  exact h i m y

/-- The cochain isomorphism intertwines the diagonal projector with selection of diagonal fibers. -/
theorem cochainFiberIso_diagonal :
    (finiteSeparableDiagonalIdempotent K L • 𝟙 E) ≫ (cochainFiberIso K L E).hom =
      (cochainFiberIso K L E).hom ≫
        fiberSelector K L E (Set.range (affineCollisionSpecDiagonalInclusion K L)) :=
  scalar_selector_square K L E _ _ fun _ m y ↦ by
    by_cases hy : y ∈ Set.range (affineCollisionSpecDiagonalInclusion K L) <;>
      simpa [hy] using moduleFiberEquiv_diagonal_smul K L m y

/-- The analogous square for the complementary idempotent selects the residual fibers. -/
theorem cochainFiberIso_residual :
    ((1 - finiteSeparableDiagonalIdempotent K L) • 𝟙 E) ≫ (cochainFiberIso K L E).hom =
      (cochainFiberIso K L E).hom ≫
        fiberSelector K L E (Set.range (affineCollisionSpecResidualInclusion K L)) :=
  scalar_selector_square K L E _ _ fun _ m y ↦ by
    by_cases hy : y ∈ Set.range (affineCollisionSpecResidualInclusion K L) <;>
      simpa [hy] using moduleFiberEquiv_residual_smul K L m y

end

end HodgeConjecture.CollisionResidues
