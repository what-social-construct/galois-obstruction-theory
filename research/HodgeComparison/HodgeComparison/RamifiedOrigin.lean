module

public import HodgeConjecture.Realization.DeRham.ProjectiveLineRamificationComparison

@[expose] public section

/-!
# Chow and supported Betti pullback at the ramified origin

For the complex projective square map, compare the absolute cycle class of
the pulled-back origin with the image of the pulled-back local Thom class.
-/

namespace GaloisObstructionTheory.HodgeComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory HodgeConjecture
open ProjectiveLineRamificationComparison ProjectiveLineSquareRamification

/-- The geometric square map acts on both local classes by its fiber length. -/
theorem ramifiedOrigin_pullbacks :
    sourceComparison (actualPull zeroClass) = (2 : ℚ) • zeroClass ∧
      supportedPull 2 ProjectiveLinePointGysin.supportedThomClass =
        (2 : ℚ) • ProjectiveLinePointGysin.supportedThomClass := by
  exact ⟨by simpa only [ramificationIndex_eq_two, Nat.cast_ofNat] using actual_zero_pull,
    supportedPull_thomClass⟩

/-- Taking the Chow cycle class and forgetting the pulled-back Thom support give
the same class in absolute degree-two Betti cohomology. -/
theorem ramifiedOrigin_cycleClass_eq_forget :
    model.cycleClass (sourceComparison (actualPull zeroClass)) =
      RelativeCochains.forget complement 2
        (supportedPull 2 ProjectiveLinePointGysin.supportedThomClass) := by
  have hCycle := LinearMap.congr_fun pull_comparison zeroClass
  change model.cycleClass (sourceComparison (actualPull zeroClass)) =
    SingularCochains.cohomologyPullback pointMap 2 (model.cycleClass zeroClass) at hCycle
  have hForget := congrArg (fun f ↦ f ProjectiveLinePointGysin.supportedThomClass)
    (supportedPull_forget 2)
  change RelativeCochains.forget complement 2 (supportedPull 2 ProjectiveLinePointGysin.supportedThomClass) =
    SingularCochains.cohomologyPullback pointMap 2
      (RelativeCochains.forget complement 2 ProjectiveLinePointGysin.supportedThomClass) at hForget
  rw [zeroClass_cycleClass] at hCycle
  rw [ProjectiveLinePointGysin.forget_supportedThomClass] at hForget
  exact hCycle.trans hForget.symm

/-- The same pullback commutes with support forgetting in every degree. -/
theorem ramifiedOrigin_forget_naturality (n : ℕ) :
    supportedPull n ≫ RelativeCochains.forget complement n =
      RelativeCochains.forget complement n ≫ SingularCochains.cohomologyPullback pointMap n :=
  RelativeCochains.cohomologyPullback_forget _ pairCondition n

end GaloisObstructionTheory.HodgeComparison
