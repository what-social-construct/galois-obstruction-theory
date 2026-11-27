module

public import GaloisObstructionTheory.Hodge.Realization.Chow.Examples.SplitOrdinaryChow
public import GaloisObstructionTheory.Hodge.Realization.Chow.Examples.SplitChowAction
public import GaloisObstructionTheory.Hodge.Realization.Chow.Examples.SplitChowDiagonal

@[expose] public section

/-!
# Restriction and extension by zero on ordinary split Chow classes

For a subset of the labels of a finite split scheme, pullback along its
inclusion restricts the point coefficients. Finite pushforward extends
them by zero. Their composite acts by the partial diagonal correspondence.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitZeroCycles

open SplitPointGeometry SplitChowCorrespondence SplitChowDiagonal

noncomputable section

universe u

variable (K : Type u) [Field K] {I : Type u}

section Finite

variable [Finite I]

/-- Pull back to a clopen subset of the split scheme and push forward along
the same inclusion. -/
def ordinaryClopenProjector (D : Set I) :
    OrdinaryZeroChow.Chow (scheme K I) →ₗ[ℚ] OrdinaryZeroChow.Chow (scheme K I) :=
  (OrdinaryZeroChow.pushforward (mapOfFunction K (Subtype.val : D → I))).comp
    (OrdinaryZeroChow.flatPullback (mapOfFunction K (Subtype.val : D → I)))

/-- The clopen push-pull keeps precisely the coordinates on the marked set. -/
theorem chowCoordinates_ordinaryClopenProjector (D : Set I)
    (z : OrdinaryZeroChow.Chow (scheme K I)) (i : I) :
    chowCoordinates K I ℚ (ordinaryChowEquiv K I (ordinaryClopenProjector K D z)) i =
      D.indicator (chowCoordinates K I ℚ (ordinaryChowEquiv K I z)) i := by
  classical
  let := Fintype.ofFinite D
  rw [ordinaryClopenProjector, LinearMap.comp_apply, ordinaryChowEquiv_pushforward,
    ordinaryChowEquiv_pullback, chowCoordinates_pushforward]
  simp only [chowCoordinates_pullback]
  by_cases h : i ∈ D
  · rw [Set.indicator_of_mem h, Finset.sum_eq_single_of_mem (⟨i, h⟩ : D) (Finset.mem_univ _)]
    · simp
    · intro s _ hs
      have hne : (s : I) ≠ i := fun he ↦ hs (Subtype.ext he)
      simp [hne]
  · rw [Set.indicator_of_notMem h]
    apply Finset.sum_eq_zero
    intro s _
    have hne : (s : I) ≠ i := fun he ↦ h (he ▸ s.property)
    simp [hne]

end Finite

/-- In labelled Chow coordinates the clopen push-pull is the action of
the diagonal correspondence weighted by the characteristic function. -/
theorem ordinaryChowEquiv_ordinaryClopenProjector_eq_action [Fintype I] [DecidableEq I]
    (D : Set I) (z : OrdinaryZeroChow.Chow (scheme K I)) :
    ordinaryChowEquiv K I (ordinaryClopenProjector K D z) =
      action K (diagonalLinear K I (D.indicator (fun _ ↦ (1 : ℚ)))) (ordinaryChowEquiv K I z) := by
  apply (chowCoordinates K I ℚ).injective
  funext i
  rw [chowCoordinates_ordinaryClopenProjector, chowCoordinates_action,
    ← matrixAlgEquiv_apply, matrix_diagonalLinear, Matrix.mulVec_diagonal]
  by_cases h : i ∈ D <;> simp [Set.indicator, h]

end

end HodgeConjecture.SplitZeroCycles
