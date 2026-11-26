module

public import GaloisObstructionTheory.Hodge.Realization.Betti.SingularDegreeZeroNaturality
public import GaloisObstructionTheory.Hodge.Realization.Betti.Examples.SplitGaloisMarkedComparison

@[expose] public section

/-!
# The split Chow action on singular cohomology

The canonical degree-zero comparison transports the existing action on
singular zero-cocycles to the cohomology of the singular cochain complex of
the split scheme's complex points. The marked Chow projector retains its
block formula under this comparison.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitSingularCohomology

open CategoryTheory Classical

noncomputable section

variable (I : Type)

/-- Degree zero of the singular cochain complex on the actual complex points. -/
abbrev Cohomology := SingularCochains.Cohomology (TopCat.of (SplitComplexPoints.Point I)) 0

/-- The original singular zero-cocycle model identifies with the cohomology
of the full cochain complex by taking the canonical zero-cocycle representative. -/
def comparison : Cohomology I ≃ₗ[ℚ] SplitBetti.Cohomology I :=
  (SingularCochains.cohomologyZeroIso (SplitComplexPoints.Point I)).toLinearEquiv

variable {I} {S : Type} [Finite S]

theorem comparison_pullback (f : S → I) (x : Cohomology I) :
    comparison S (SingularCochains.cohomologyPullback
      (TopCat.ofHom (SplitComplexPoints.mapContinuous f)) 0 x) =
    SplitBetti.pullback f (comparison I x) :=
  SingularDegreeZeroNaturality.cohomologyZeroIso_pullback
    (SplitComplexPoints.mapContinuous f) x

variable (I) [Finite I]

/-- The existing split cycle class on the full singular cochain cohomology. -/
def cycleClass : SplitZeroCycles.Chow ℂ I ℚ ≃ₗ[ℚ] Cohomology I :=
  (SplitBetti.cycleClass I).trans (comparison I).symm

variable [Fintype I]

/-- The Chow convolution action transported to the full singular cochain cohomology. -/
def realization : SplitChowCorrespondence.EndAlgebra ℂ I →ₐ[ℚ] Module.End ℚ (Cohomology I) :=
  let e := (comparison I).symm
  (AlgEquiv.ofLinearEquiv e.conj e.conj_id (fun a b ↦ e.conj_comp b a)).toAlgHom.comp
    (SplitBetti.realization I)

theorem comparison_realization (c : SplitChowCorrespondence.EndAlgebra ℂ I) (x : Cohomology I) :
    comparison I (realization I c x) = SplitBetti.realization I c (comparison I x) :=
  (comparison I).apply_symm_apply _

theorem realization_cycleClass (c : SplitChowCorrespondence.EndAlgebra ℂ I)
    (z : SplitZeroCycles.Chow ℂ I ℚ) :
    realization I c (cycleClass I z) = cycleClass I (SplitChowCorrespondence.action ℂ c z) := by
  apply (comparison I).injective
  rw [comparison_realization]
  simpa only [cycleClass, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using
    SplitBetti.realization_cycleClass I c z

section Marked

variable {G : Type} [Group G] [Finite G] (D : Subgroup G)

local instance : Fintype (SplitGaloisResidual.Complement D) := Fintype.ofFinite _

/-- The distinguished point and residual coordinates on actual degree-zero
cohomology of the marked split sheet scheme. -/
def markedBlockCoordinates : Cohomology (Option (SplitGaloisResidual.Complement D)) ≃ₗ[ℚ]
    ℚ × SplitBetti.Cohomology (SplitGaloisResidual.Complement D) :=
  (comparison _).trans (SplitBettiTateBlock.blockCoordinates _)

/-- The original marked Chow projector has the canonical graph action on
actual singular degree-zero cohomology. -/
theorem markedProjector_square (x : Cohomology (Option (SplitGaloisResidual.Complement D))) :
    markedBlockCoordinates D (realization _ (SplitGaloisMarkedComparison.markedProjector D) x) =
      ClassGraphProjector.operator (SplitGaloisMarkedComparison.generatedClass D)
        (markedBlockCoordinates D x) := by
  unfold markedBlockCoordinates
  simp only [LinearEquiv.trans_apply, comparison_realization]
  rw [← SplitGaloisMarkedComparison.markedProjector_realizes,
    SplitBettiTateBlock.realization_apply, LinearEquiv.symm_apply_apply,
    SplitBetti.realization_apply]

end Marked

end

end HodgeConjecture.SplitSingularCohomology
