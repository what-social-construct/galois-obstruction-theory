module

public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionGeometricPoints
public import GaloisObstructionTheory.Jacobian.General.Galois.EquivariantEvaluation
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RepresentationTheory.Rep.Basic

@[expose] public section

/-!
# The permutation module and its coordinate projector

For a finite set with a group action, sending each sheet's basis vector to its
characteristic function identifies the free permutation module with
the module of coefficient functions. A group-invariant set of sheets
determines compatible projectors in these two representations.
-/

set_option autoImplicit false

namespace HodgeConjecture

open CategoryTheory MonoidAlgebra
open scoped MonoidAlgebra CollisionIdeals

noncomputable section

variable (R G S : Type*) [CommRing R] [Group G] [MulAction G S]

/-- The free permutation representation on the sheets. -/
abbrev sheetPermutationRepresentation : Rep R G :=
  (Rep.linearization R G).obj (Action.ofMulAction G S)

/-- The action on functions is pullback by the inverse permutation. -/
def sheetCoordinateRepresentation : Rep R G := Rep.of (X := S → R)
  { toFun g :=
      { toFun f := fun s => f (g⁻¹ • s)
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    map_one' := by ext f s; simp
    map_mul' g h := by ext f s; simp [mul_inv_rev, mul_smul] }

@[simp]
theorem sheetCoordinateRepresentation_apply (g : G) (f : S → R) (s : S) :
    (sheetCoordinateRepresentation R G S).ρ g f s = f (g⁻¹ • s) :=
  rfl

/-- The basis-to-coordinate map is an isomorphism of representations. -/
def sheetBasisIso [Finite S] :
    sheetPermutationRepresentation R G S ≅ sheetCoordinateRepresentation R G S := by
  let coordinates : R[S] ≃ₗ[R] (S → R) :=
    (coeffLinearEquiv R).trans (Finsupp.linearEquivFunOnFinite R R S)
  refine Rep.mkIso ((Representation.linearizeOfMulActionIso R G S).trans
    (Representation.Equiv.mk coordinates ?_))
  intro g
  apply LinearMap.ext
  intro v
  funext s
  exact Representation.coeff_ofMulAction g v s

@[simp]
theorem sheetBasisIso_apply [Finite S] (v : R[S]) (s : S) :
    (sheetBasisIso R G S).hom.hom v s = v.coeff s :=
  rfl

/-- The basis vector at `s` maps to its characteristic function. -/
theorem sheetBasisIso_single [Finite S] [DecidableEq S] (s : S) :
    (sheetBasisIso R G S).hom.hom (MonoidAlgebra.single s 1) =
      (Pi.single s (1 : R) : S → R) := by
  funext t
  change (Finsupp.single s (1 : R)) t = (Pi.single s (1 : R) : S → R) t
  by_cases h : s = t
  · subst t
    simp
  · simp [Ne.symm h]

variable {G S}

/-- Projection onto the coordinates indexed by an invariant set of sheets. -/
def sheetCoordinateProjector (D : Set S) (hD : ∀ (g : G) s, g • s ∈ D ↔ s ∈ D) :
    sheetCoordinateRepresentation R G S ⟶ sheetCoordinateRepresentation R G S := by
  classical
  refine Rep.ofHom
    { toLinearMap :=
        { toFun := fun f s => if s ∈ D then f s else 0
          map_add' := by intro f k; funext s; by_cases hs : s ∈ D <;> simp [hs]
          map_smul' := by intro r f; funext s; by_cases hs : s ∈ D <;> simp [hs] }
      isIntertwining' := ?_ }
  intro g
  apply LinearMap.ext
  intro f
  funext s
  change (if s ∈ D then f (g⁻¹ • s) else 0) =
    if g⁻¹ • s ∈ D then f (g⁻¹ • s) else 0
  rw [hD]

open Classical in
@[simp]
theorem sheetCoordinateProjector_apply (D : Set S) (hD : ∀ (g : G) s, g • s ∈ D ↔ s ∈ D)
    (f : S → R) (s : S) :
    (sheetCoordinateProjector R D hD).hom f s = if s ∈ D then f s else 0 :=
  rfl

/-- Retain the coefficients supported on the selected sheets. -/
def filterSheetCoefficients (D : Set S) : R[S] →ₗ[R] R[S] := by
  classical
  let filter : (S →₀ R) →ₗ[R] (S →₀ R) :=
    { Finsupp.filterAddHom (· ∈ D) with map_smul' := fun _ _ => Finsupp.filter_smul }
  exact (coeffLinearEquiv R).symm.toLinearMap ∘ₗ filter ∘ₗ (coeffLinearEquiv R).toLinearMap

open Classical in
/-- Filtering keeps the coefficient at a sheet precisely when it is selected. -/
theorem filterSheetCoefficients_coeff (D : Set S) (v : R[S]) (s : S) :
    (filterSheetCoefficients R D v).coeff s = if s ∈ D then v.coeff s else 0 :=
  rfl

/-- Projection retaining the basis coefficients in the marked invariant set. -/
def sheetPermutationProjector (D : Set S) (hD : ∀ (g : G) s, g • s ∈ D ↔ s ∈ D) :
    sheetPermutationRepresentation R G S ⟶ sheetPermutationRepresentation R G S := by
  classical
  refine Rep.ofHom
    { toLinearMap := filterSheetCoefficients R D
      isIntertwining' := ?_ }
  intro g
  apply LinearMap.ext
  intro v
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro s
  change (filterSheetCoefficients R D (Representation.ofMulAction R G S g v)).coeff s =
    (Representation.ofMulAction R G S g (filterSheetCoefficients R D v)).coeff s
  simp only [filterSheetCoefficients_coeff, Representation.coeff_ofMulAction, hD]

open Classical in
@[simp]
theorem sheetPermutationProjector_coeff (D : Set S) (hD : ∀ (g : G) s, g • s ∈ D ↔ s ∈ D)
    (v : R[S]) (s : S) :
    ((sheetPermutationProjector R D hD).hom v).coeff s = if s ∈ D then v.coeff s else 0 :=
  filterSheetCoefficients_coeff R D v s

/-- The basis-to-coordinate isomorphism intertwines the two projectors. -/
theorem sheetRepresentation_square [Finite S] (D : Set S)
    (hD : ∀ (g : G) s, g • s ∈ D ↔ s ∈ D) :
    sheetPermutationProjector R D hD ≫ (sheetBasisIso R G S).hom =
      (sheetBasisIso R G S).hom ≫ sheetCoordinateProjector R D hD := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  funext s
  classical
  exact filterSheetCoefficients_coeff R D v s

variable (K L N : Type*) [Field K] [Field L] [Field N] [Algebra K L] [Algebra K N]

local notation "Σ" => (L →ₐ[K] N)

/-- The distinguished set of pairs consists of the equal pairs. -/
def galoisDiagonalSheetPairs : Set (Σ × Σ) := {p | p.1 = p.2}

theorem galoisDiagonalSheetPairs_invariant (g : N ≃ₐ[K] N) (p : Σ × Σ) :
    g • p ∈ galoisDiagonalSheetPairs K L N ↔ p ∈ galoisDiagonalSheetPairs K L N :=
  (MulAction.injective g).eq_iff

/-- The permutation-to-coordinate projector comparison for the collision
sheet pairs, with their given Galois action by postcomposition. -/
theorem galoisSheetRepresentation_square [FiniteDimensional K L] :
    let D := galoisDiagonalSheetPairs K L N
    let hD := galoisDiagonalSheetPairs_invariant K L N
    let b := sheetBasisIso R (N ≃ₐ[K] N) (Σ × Σ)
    sheetPermutationProjector R D hD ≫ b.hom = b.hom ≫ sheetCoordinateProjector R D hD :=
  sheetRepresentation_square R _ _

end

section GeometricCoordinates

open AlgebraicGeometry
open scoped TensorProduct

universe u

variable (R : Type*) [CommRing R]
variable (K L N Ω : Type u) [Field K] [Field L] [Field N] [Field Ω]
  [Algebra K L] [Algebra K N] [Algebra K Ω] [Algebra N Ω] [IsScalarTower K N Ω]
  [FiniteDimensional K L] [IsNormalClosure K L N]

local notation "Sheets" => (L →ₐ[K] N) × (L →ₐ[K] N)
local notation "Points" => AffineAlgebraPoint K (CollisionAlgebra K L) Ω
local notation "points" => normalClosureCollisionPointEquiv K L N Ω

/-- The basis-to-coordinate map with coordinates indexed by scheme points
over the chosen extension of the normal closure. -/
noncomputable def galoisGeometricPointBasisEquiv : R[Sheets] ≃ₗ[R] (Points → R) :=
  (Representation.equivOfIso (sheetBasisIso R (N ≃ₐ[K] N) Sheets)).toLinearEquiv.trans
    (LinearEquiv.piCongrLeft' R (fun _ => R) points)

@[simp]
theorem galoisGeometricPointBasisEquiv_apply (v : R[Sheets]) (p : Sheets) :
    galoisGeometricPointBasisEquiv R K L N Ω v (points p) = v.coeff p := by
  change (sheetBasisIso R (N ≃ₐ[K] N) Sheets).hom.hom v ((points).symm (points p)) = v.coeff p
  rw [Equiv.symm_apply_apply, sheetBasisIso_apply]

open Classical in
/-- A basis vector maps to the characteristic function of the corresponding
scheme point. -/
theorem galoisGeometricPointBasisEquiv_single (p : Sheets) :
    galoisGeometricPointBasisEquiv R K L N Ω (MonoidAlgebra.single p 1) =
      (Pi.single (points p) 1 : Points → R) := by
  classical
  funext z
  obtain ⟨q, rfl⟩ := (points).surjective z
  rw [galoisGeometricPointBasisEquiv_apply]
  change (Finsupp.single p (1 : R)) q = (Pi.single (points p) 1 : Points → R) (points q)
  by_cases h : p = q
  · subst q
    simp
  · simp [Ne.symm h]

open Classical in
/-- In geometric point coordinates the permutation projector retains exactly
the points that factor through the relative diagonal. -/
theorem galoisGeometricPointBasisEquiv_projector (v : R[Sheets]) (z : Points) :
    galoisGeometricPointBasisEquiv R K L N Ω
        ((sheetPermutationProjector R (galoisDiagonalSheetPairs K L N)
          (galoisDiagonalSheetPairs_invariant K L N)).hom v) z =
      if ∃ x : AffineAlgebraPoint K L Ω, x ≫ collisionDiagonalPointMap K L = z then
        galoisGeometricPointBasisEquiv R K L N Ω v z else 0 := by
  obtain ⟨p, rfl⟩ := (points).surjective z
  simp only [galoisGeometricPointBasisEquiv_apply, normalClosureCollisionPointEquiv_diagonal_iff]
  exact sheetPermutationProjector_coeff R (galoisDiagonalSheetPairs K L N)
    (galoisDiagonalSheetPairs_invariant K L N) v p

/-- An automorphism of the larger field acts on point coordinates by
pullback along its inverse, and on the permutation module by its restriction
to the normal closure. -/
theorem galoisGeometricPointBasisEquiv_action [Normal K N]
    (g : Ω ≃ₐ[K] Ω) (v : R[Sheets]) (z : Points) :
    galoisGeometricPointBasisEquiv R K L N Ω
        ((Representation.ofMulAction R (N ≃ₐ[K] N) Sheets)
          (AlgEquiv.restrictNormalHom N g) v) z =
      galoisGeometricPointBasisEquiv R K L N Ω v
        (affineAlgebraPointEquiv K Ω Ω g.symm.toAlgHom ≫ z) := by
  obtain ⟨p, rfl⟩ := (points).surjective z
  rw [← normalClosureCollisionPointEquiv_restrictNormal K L N Ω g.symm,
    galoisGeometricPointBasisEquiv_apply, galoisGeometricPointBasisEquiv_apply,
    Representation.coeff_ofMulAction]
  rw [← map_inv]
  rfl

end GeometricCoordinates

end HodgeConjecture
