module

public import HodgeComparison.Selection.ProjectiveLineFinitePointComparison

@[expose] public section

/-!
# Finite-point supports and their absolute realization

The normalized Gysin class at a finite complex point of the projective line is
independent of the invertible affine coordinate. Forgetting its support sends
the classes at all such points to the same absolute Betti generator.
-/

namespace GaloisObstructionTheory.HodgeComparison

open HodgeConjecture ProjectiveLineFinitePointSupport ProjectiveLineFinitePointGysin

/-- The singleton support determines the finite label. -/
theorem finitePoint_support_injective : Function.Injective support := by
  intro a b h
  exact ProjectiveLineComplexPoints.finite_injective (Set.singleton_injective h)

/-- Gysin maps with the same support agree for all invertible affine changes
of normal coordinate, already in cohomology with supports. -/
theorem finitePoint_supportedGysin_coordinate_independent (a : ℂ) (u v : ℂˣ) :
    supportedGysin a u = supportedGysin a v :=
  supportedGysin_coordinate_independent a u v

/-- Different singleton supports can give the same absolute class. Both
images are computed on the unit in the cohomology of their own support.
The absolute image also agrees with the ordinary cycle class at that point. -/
theorem finitePoint_distinct_supports_same_absolute_class {a b : ℂ} (hab : a ≠ b) (u v : ℂˣ) :
    support a ≠ support b ∧
      gysin a u (pointUnit a) = gysin b v (pointUnit b) ∧
      gysin a u (pointUnit a) =
        ProjectiveLineFinitePointComparison.model.cycleClass
          (ProjectiveLineFinitePointComparison.pointClass a) := by
  refine ⟨fun h ↦ hab (finitePoint_support_injective h), ?_,
    ProjectiveLineFinitePointComparison.gysin_pointUnit_eq_cycleClass a u⟩
  rw [gysin_pointUnit, gysin_pointUnit]

/-- No function on absolute classes recovers the singleton support of every
finite point, even with the normal coordinate fixed at scale one. -/
theorem finitePoint_no_support_recovery :
    ¬ ∃ recover : AbsoluteH2 → Set ProjectiveLineComplexPoints.Point,
      ∀ a : ℂ, recover (gysin a 1 (pointUnit a)) = support a := by
  rintro ⟨recover, h⟩
  obtain ⟨hs, hc, _⟩ :=
    finitePoint_distinct_supports_same_absolute_class (a := 0) (b := 1) zero_ne_one 1 1
  exact hs ((h 0).symm.trans ((congrArg recover hc).trans (h 1)))

end GaloisObstructionTheory.HodgeComparison
