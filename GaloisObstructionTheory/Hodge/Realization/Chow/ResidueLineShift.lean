module

public import GaloisObstructionTheory.Hodge.Realization.Chow.ResidueFamilyRank

@[expose] public section

/-!
# Shifts of a line supported at one residue point

The cone of the map from a line in degree `j + 1` to zero is a line in
degree `j`. Its cone relation determines the sign of every shifted line.
-/

namespace HodgeConjecture.ResiduePerfectK0

open CategoryTheory CategoryTheory.Limits SplitEulerRank

noncomputable section

universe u w

private theorem fieldLine_cone_to_zero (K : Type u) [Field K] (j : ℤ) :
    IsCone (fieldLine K (j + 1)) (zeroComplex K) (fieldLine K j) := by
  let f : (fieldLine K (j + 1)).complex ⟶ (zeroComplex K).complex := 0
  have hz (i : ℤ) : IsZero ((zeroComplex K).complex.X i) := isZero_zero _
  have hoff (i : ℤ) (hi : i ≠ j) : IsZero ((CochainComplex.mappingCone f).X i) :=
    (CochainComplex.mappingCone.isZero_X_iff f i).2
      ⟨HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega), hz i⟩
  refine ⟨f, ⟨HomologicalComplex.Hom.isoOfComponents (fun i ↦ ?_) ?_⟩⟩
  · by_cases hi : i = j
    · subst i
      exact HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j (ModuleCat.of K K) ≪≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (j + 1) (ModuleCat.of K K)).symm ≪≫
        isoBiprodZero (hz j) ≪≫ (HomologicalComplex.homotopyCofiber.XIsoBiprod f j (j + 1) rfl).symm
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).iso (hoff i hi)
  · intro i l hil
    by_cases hi : i = j
    · apply (hoff l ?_).eq_of_tgt
      change i + 1 = l at hil
      omega
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _

variable {S : Type w} (k : S → Type u) [∀ s, Field (k s)]

/-- The alternating sign of a shift holds in the integral family quotient itself. -/
theorem coordinateLine_class_shift (s : S) (j : ℤ) :
    ofFamily (coordinateLine k s j) = (j.negOnePow : ℤ) • ofFamily (coordinateLine k s 0) := by
  classical
  have step (n : ℤ) : ofFamily (coordinateLine k s n) = -ofFamily (coordinateLine k s (n + 1)) := by
    let Z : Family k := fun x ↦ zeroComplex (k x)
    have h : ConeTriple (coordinateLine k s (n + 1)) Z (coordinateLine k s n) := by
      intro x
      by_cases hx : x = s
      · subst x
        simpa [coordinateLine, restrictExtend, Z] using fieldLine_cone_to_zero (k s) n
      · simpa [coordinateLine, restrictExtend, Z, hx] using
          (show IsCone (zeroComplex (k x)) (zeroComplex (k x)) (zeroComplex (k x)) from
            ⟨0, nonempty_zeroComplex_iso_mappingCone (k x)⟩)
    simpa [Z, ofFamily_zero] using ofFamily_cone h
  have succStep (n : ℤ) : ofFamily (coordinateLine k s (n + 1)) =
      -ofFamily (coordinateLine k s n) := by
    simpa using congrArg Neg.neg (step n).symm
  have predSign (n : ℤ) : (n - 1).negOnePow = -n.negOnePow := by
    simpa using congrArg Neg.neg (Int.negOnePow_succ (n - 1)).symm
  induction j using Int.induction_on with
  | zero => simp
  | succ n hn => rw [succStep, hn, Int.negOnePow_succ, Units.val_neg, neg_smul]
  | pred n hn => rw [step, sub_add_cancel, hn, predSign, Units.val_neg, neg_smul]

end

end HodgeConjecture.ResiduePerfectK0
