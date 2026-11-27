module

public import GaloisObstructionTheory.Hodge.Boundary.Examples.SquareCover
public import HodgeComparison.FinitePoint
public import HodgeComparison.OrdinaryProjectors
public import HodgeComparison.RamifiedOrigin

@[expose] public section

/-!
# The square cover in Chow and Betti cohomology

This comparison package imports the affine collision algebra from the main
paper and the projective-line cycle and Gysin maps from the pinned Hodge
source. Run `lake -d research/HodgeComparison build` from the repository root.
-/

namespace GaloisObstructionTheory.HodgeComparison

open HodgeConjecture
open ProjectiveLineRamificationComparison ProjectiveLineSquareRamification

/-- The affine collision fiber over the origin has dimension equal to the local
scheme-fiber multiplicity used in the projective-line comparison. -/
theorem origin_fiber_finrank_eq_ramificationIndex :
    Module.finrank ℂ (SquareCover.Collision (0 : ℂ)) = ramificationIndex :=
  (SquareCover.origin_fiber_finrank ℂ).trans ramificationIndex_eq_two.symm

/-- The dimension of the doubled affine fiber gives both pullback coefficients. -/
theorem origin_pullbacks_fiber_finrank :
    sourceComparison (actualPull zeroClass) =
        (Module.finrank ℂ (SquareCover.Collision (0 : ℂ)) : ℚ) • zeroClass ∧
      supportedPull 2 ProjectiveLinePointGysin.supportedThomClass =
        (Module.finrank ℂ (SquareCover.Collision (0 : ℂ)) : ℚ) •
          ProjectiveLinePointGysin.supportedThomClass := by
  rw [SquareCover.origin_fiber_finrank ℂ]
  exact ramifiedOrigin_pullbacks

end GaloisObstructionTheory.HodgeComparison
