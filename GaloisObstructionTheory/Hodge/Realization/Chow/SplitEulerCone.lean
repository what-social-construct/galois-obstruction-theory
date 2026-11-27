module

public import GaloisObstructionTheory.Hodge.Realization.Chow.SplitEulerRank
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Euler ranks of mapping cones on a finite split scheme

For a cochain map of bounded representatives, the degree-`i` cone term
has the source in degree `i + 1` and the target in degree `i`. This gives
the mapping-cone relation for the integer Euler rank and for its ordinary
rational Chow class on a finite family of points.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitEulerRank

open CategoryTheory SplitPointGeometry SplitZeroCycles

noncomputable section

universe u
variable {K : Type u} [Field K] {E F : BoundedComplex K}

/-- The two summands of a term in the cochain mapping cone. -/
def coneTermEquiv (f : E.complex ⟶ F.complex) (i : ℤ) :
    (CochainComplex.mappingCone f).X i ≃ₗ[K] E.complex.X (i + 1) × F.complex.X i :=
  (HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) rfl ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv

/-- The mapping cone is bounded on the union of the shifted source and target bounds. -/
def boundedCone (f : E.complex ⟶ F.complex) : BoundedComplex K where
  complex := CochainComplex.mappingCone f
  termFinite i := by
    let := E.termFinite (i + 1)
    let := F.termFinite i
    exact Module.Finite.equiv (coneTermEquiv (E := E) (F := F) f i).symm
  degrees := E.degrees.image (fun j ↦ j - 1) ∪ F.degrees
  zeroOutside i hi := by
    have hE : i + 1 ∉ E.degrees := fun hj ↦
      hi (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i + 1, hj, by omega⟩))
    have hF : i ∉ F.degrees := fun hj ↦ hi (Finset.mem_union_right _ hj)
    let := E.zeroOutside _ hE
    let := F.zeroOutside _ hF
    exact ⟨fun x y ↦ (coneTermEquiv (E := E) (F := F) f i).injective (Subsingleton.elim _ _)⟩

open CategoryTheory.Limits in
/-- The cone of the endomorphism of the zero representative is again zero. -/
theorem nonempty_zeroComplex_iso_mappingCone (K : Type u) [Field K] :
    Nonempty ((zeroComplex K).complex ≅ CochainComplex.mappingCone
      (0 : (zeroComplex K).complex ⟶ (zeroComplex K).complex)) := by
  refine ⟨HomologicalComplex.isZero_zero.iso ?_⟩
  apply (IsZero.iff_id_eq_zero _).2
  apply HomologicalComplex.hom_ext
  intro i
  exact ((CochainComplex.mappingCone.isZero_X_iff
    (0 : (zeroComplex K).complex ⟶ (zeroComplex K).complex) i).2
    ⟨isZero_zero _, isZero_zero _⟩).eq_of_src _ _

/-- Euler rank is additive on the cochain mapping-cone triangle. -/
theorem eulerChar_boundedCone (f : E.complex ⟶ F.complex) :
    (boundedCone (E := E) (F := F) f).complex.eulerChar =
      F.complex.eulerChar - E.complex.eulerChar := by
  classical
  let U := (boundedCone (E := E) (F := F) f).degrees
  have hF (i : ℤ) (hi : i ∉ U) : Subsingleton (F.complex.X i) :=
    F.zeroOutside i (fun hj ↦ hi (Finset.mem_union_right _ hj))
  have hE (j : ℤ) (hj : j ∉ U.image (fun i ↦ i + 1)) : Subsingleton (E.complex.X j) := by
    apply E.zeroOutside j
    intro hjE
    exact hj (Finset.mem_image.mpr ⟨j - 1,
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hjE, rfl⟩), by omega⟩)
  rw [eulerChar_eq_sum _ U (boundedCone (E := E) (F := F) f).zeroOutside,
    eulerChar_eq_sum F U hF, eulerChar_eq_sum E _ hE,
    Finset.sum_image (fun _ _ _ _ h ↦ by omega), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let := E.termFinite (i + 1)
  let := F.termFinite i
  have hr : Module.finrank K ((boundedCone (E := E) (F := F) f).complex.X i) =
      Module.finrank K (E.complex.X (i + 1)) + Module.finrank K (F.complex.X i) :=
    (coneTermEquiv (E := E) (F := F) f i).finrank_eq.trans (Module.finrank_prod ..)
  rw [hr, Nat.cast_add, (ComplexShape.up ℤ).χ_next (i := i) (j := i + 1) rfl, Units.val_neg]
  ring

variable (K) (S : Type u) [Fintype S]

/-- The Euler-rank Chow class takes a pointwise cone to the difference of classes. -/
theorem eulerRankClass_boundedCone (E F : S → BoundedComplex K)
    (f : ∀ s, (E s).complex ⟶ (F s).complex) :
    eulerRankClass K S (fun s ↦ boundedCone (E := E s) (F := F s) (f s)) =
      eulerRankClass K S F - eulerRankClass K S E := by
  apply (ordinaryChowEquiv K S).injective
  apply (chowCoordinates K S ℚ).injective
  funext s
  simp only [map_sub, Pi.sub_apply, eulerRankClass_coordinate, eulerChar_boundedCone, Int.cast_sub]

end

end HodgeConjecture.SplitEulerRank
