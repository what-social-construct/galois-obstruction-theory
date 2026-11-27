module

public import GaloisObstructionTheory.Hodge.Collision.CollisionResidueProduct
public import GaloisObstructionTheory.Hodge.Collision.ModuleFiberNaturality

@[expose] public section

/-!
# Fibers of modules over the collision algebra

Each module over the finite separable tensor square is the product of its
fibers at the closed points. Linear maps act by base change on each fiber.
The two geometric idempotents retain the fibers on their respective components.
-/

set_option autoImplicit false

namespace HodgeConjecture.CollisionResidues

open AlgebraicGeometry
open scoped TensorProduct

noncomputable section

universe u v w

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

local notation "C" => CollisionAlgebra K L
local notation "Y" => Spec (CommRingCat.of (CollisionAlgebra K L))

attribute [local instance] artinianRing reducedRing affineResidueAlgebra

/-- The residue-field decomposition of a module over the collision algebra. -/
def moduleFiberEquiv (M : Type v) [AddCommGroup M] [Module C M] :
    M ≃ₗ[C] ((y : Y) → (Y).residueField y ⊗[C] M) :=
  artinianModuleFiberEquiv C M

variable {M : Type v} {M' : Type w} [AddCommGroup M] [Module (CollisionAlgebra K L) M]
  [AddCommGroup M'] [Module (CollisionAlgebra K L) M']

@[simp] theorem moduleFiberEquiv_apply (m : M) (y : Y) :
    moduleFiberEquiv K L M m y = 1 ⊗ₜ[C] m :=
  artinianModuleFiberEquiv_apply C M m y

/-- The module comparison square over the finite separable tensor square. -/
theorem moduleFiberEquiv_natural (f : M →ₗ[C] M') :
    (moduleFiberEquiv K L M').toLinearMap ∘ₗ f =
      LinearMap.piMap (fun y : Y ↦ f.lTensor ((Y).residueField y)) ∘ₗ
        (moduleFiberEquiv K L M).toLinearMap :=
  artinianModuleFiberEquiv_natural C f

open Classical in
/-- The diagonal idempotent acts as the identity on diagonal fibers and as zero elsewhere. -/
theorem moduleFiberEquiv_diagonal_smul (m : M) (y : Y) :
    moduleFiberEquiv K L M (finiteSeparableDiagonalIdempotent K L • m) y =
      if y ∈ Set.range (affineCollisionSpecDiagonalInclusion K L)
        then moduleFiberEquiv K L M m y else 0 := by
  change artinianModuleFiberEquiv C M _ y = _
  rw [artinianModuleFiberEquiv_smul_apply, affineResidueEvaluation_diagonalIdempotent]
  by_cases hy : y ∈ Set.range (affineCollisionSpecDiagonalInclusion K L) <;> simp [hy]

open Classical in
/-- The complementary idempotent acts as the identity on residual fibers and as zero elsewhere. -/
theorem moduleFiberEquiv_residual_smul (m : M) (y : Y) :
    moduleFiberEquiv K L M ((1 - finiteSeparableDiagonalIdempotent K L) • m) y =
      if y ∈ Set.range (affineCollisionSpecResidualInclusion K L)
        then moduleFiberEquiv K L M m y else 0 := by
  change artinianModuleFiberEquiv C M _ y = _
  rw [artinianModuleFiberEquiv_smul_apply, affineResidueEvaluation_residualIdempotent]
  by_cases hy : y ∈ Set.range (affineCollisionSpecResidualInclusion K L) <;> simp [hy]

end

end HodgeConjecture.CollisionResidues
