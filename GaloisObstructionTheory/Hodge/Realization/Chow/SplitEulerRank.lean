module

public import GaloisObstructionTheory.Hodge.Realization.Chow.Examples.SplitClopenAction
public import Mathlib.Algebra.Homology.EulerCharacteristic

@[expose] public section

/-!
# Euler ranks of bounded complexes on a finite split scheme

A family of bounded complexes of finite-dimensional vector spaces assigns
an integer Euler rank to each split point. Its ordinary zero-cycle class is
the degree-zero Chern character on these representatives. Restricting to a
subset of the points and extending by zero agrees with the Chow action of
the corresponding partial diagonal.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitEulerRank

open CategoryTheory SplitPointGeometry SplitZeroCycles SplitChowCorrespondence SplitChowDiagonal

noncomputable section

universe u

variable {K S : Type u} [Field K]

/-- A bounded cochain representative over one split point. -/
structure BoundedComplex (K : Type u) [Field K] where
  complex : CochainComplex (ModuleCat.{u} K) ℤ
  termFinite : ∀ i, Module.Finite K (complex.X i)
  degrees : Finset ℤ
  zeroOutside : ∀ i ∉ degrees, Subsingleton (complex.X i)

/-- Mathlib's Euler characteristic evaluates on any chosen bound for the complex. -/
theorem eulerChar_eq_sum (E : BoundedComplex K) (degrees : Finset ℤ)
    (h : ∀ i ∉ degrees, Subsingleton (E.complex.X i)) :
    E.complex.eulerChar = ∑ i ∈ degrees,
      ((ComplexShape.up ℤ).χ i : ℤ) * Module.finrank K (E.complex.X i) := by
  apply HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset
  apply (GradedObject.finrankSupport_subset_iff E.complex.X (degrees : Set ℤ)).mpr
  intro i hi
  let := h i hi
  exact Module.finrank_zero_of_subsingleton

/-- The zero representative on a point outside the selected components. -/
def zeroComplex (K : Type u) [Field K] : BoundedComplex K where
  complex := HomologicalComplex.zero
  degrees := ∅
  zeroOutside _ _ := ModuleCat.isZero_iff_subsingleton.mp (Limits.isZero_zero _)
  termFinite i := by
    let V := (HomologicalComplex.zero : CochainComplex (ModuleCat.{u} K) ℤ).X i
    let : Subsingleton V := ModuleCat.isZero_iff_subsingleton.mp (Limits.isZero_zero _)
    exact Module.Finite.of_surjective (0 : K →ₗ[K] V) (fun v ↦ ⟨0, Subsingleton.elim _ v⟩)

@[simp] theorem eulerChar_zeroComplex : (zeroComplex K).complex.eulerChar = 0 := by
  rw [eulerChar_eq_sum _ _ (zeroComplex K).zeroOutside]
  exact Finset.sum_empty

open Classical in
/-- The restriction of a split family to the selected components, extended by zero. -/
def restrictExtend (D : Set S) (E : S → BoundedComplex K) (s : S) : BoundedComplex K :=
  if s ∈ D then E s else zeroComplex K

variable (K S) [Fintype S]

/-- The ordinary rational zero-cycle with point coefficients equal to Euler ranks. -/
def eulerRankClass (E : S → BoundedComplex K) : OrdinaryZeroChow.Chow (scheme K S) :=
  OrdinaryZeroChow.classMap _ ((OrdinaryZeroChow.zeroCyclesEquiv _).symm
    (cyclesOfFunction K S (fun s ↦ (E s).complex.eulerChar)))

@[simp] theorem eulerRankClass_coordinate (E : S → BoundedComplex K) (s : S) :
    chowCoordinates K S ℚ (ordinaryChowEquiv K S (eulerRankClass K S E)) s =
      ((E s).complex.eulerChar : ℚ) := by
  rw [eulerRankClass, ordinaryChowEquiv_classMap, chowCoordinates_classMap]
  exact coordinates_cyclesOfFunction K S _ s

/-- In degree zero the point coefficient is the dimension of the vector space. -/
theorem eulerRankClass_coordinate_of_concentrated (E : S → BoundedComplex K) (s : S)
    (h : ∀ i : ℤ, i ≠ 0 → Subsingleton ((E s).complex.X i)) :
    chowCoordinates K S ℚ (ordinaryChowEquiv K S (eulerRankClass K S E)) s =
      (Module.finrank K ((E s).complex.X 0) : ℚ) := by
  rw [eulerRankClass_coordinate, eulerChar_eq_sum (E s) {0} (by simpa using h)]
  simp [ComplexShape.χ]

/-- On bounded split representatives the degree-zero Chern character intertwines
restriction and extension by zero with flat pullback followed by finite pushforward. -/
theorem eulerRankClass_restrictExtend (D : Set S) (E : S → BoundedComplex K) :
    eulerRankClass K S (restrictExtend D E) =
      ordinaryClopenProjector K D (eulerRankClass K S E) := by
  apply (ordinaryChowEquiv K S).injective
  apply (chowCoordinates K S ℚ).injective
  funext s
  rw [eulerRankClass_coordinate, chowCoordinates_ordinaryClopenProjector]
  by_cases hs : s ∈ D <;> simp [restrictExtend, hs, Set.indicator]

/-- In the labelled realization the same operation is the action of the
partial diagonal weighted by the marked set's indicator. -/
theorem ordinaryChowEquiv_eulerRankClass_restrictExtend [DecidableEq S] (D : Set S)
    (E : S → BoundedComplex K) :
    ordinaryChowEquiv K S (eulerRankClass K S (restrictExtend D E)) =
      action K (diagonalLinear K S (D.indicator (fun _ ↦ (1 : ℚ))))
        (ordinaryChowEquiv K S (eulerRankClass K S E)) := by
  rw [eulerRankClass_restrictExtend, ordinaryChowEquiv_ordinaryClopenProjector_eq_action]

end

end HodgeConjecture.SplitEulerRank
