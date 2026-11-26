module

public import GaloisObstructionTheory.Hodge.Cycles.EtaleFiberLength
public import GaloisObstructionTheory.Hodge.Cycles.PointSupport
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

@[expose] public section

/-!
# Cycle pullback by finite fibers

Each point is weighted by the length of its local ring in the scheme fiber.
For étale morphisms this is one. The point-support equivalence identifies
these coefficients with those of the actual integral closed subschemes.
-/

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u v

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The multiplicity is the length of the actual local scheme-fiber ring. -/
def finiteFiberMultiplicity (x : X) : ℕ :=
  (Module.length ((f.fiber (f.base x)).presheaf.stalk (f.asFiber x))
    ((f.fiber (f.base x)).presheaf.stalk (f.asFiber x))).toNat

/-- Every point of an étale fiber has multiplicity one. -/
theorem finiteFiberMultiplicity_of_etale [Etale f] (x : X) :
    finiteFiberMultiplicity f x = 1 := by
  simp only [finiteFiberMultiplicity, fiberStalkLength_eq_one_of_formallyUnramified,
    ENat.toNat_one]

theorem finiteFiberPullback_support_finite (R : Type v) [Semiring R]
    [IsFinite f] (c : Cycles Y R) :
    (Function.support (fun W : IntegralClosedSubscheme X ↦
      c (pointSupport Y (f.base (ambientGenericPoint W))) *
        (finiteFiberMultiplicity f (ambientGenericPoint W) : R))).Finite := by
  classical
  have hs : (f.base ⁻¹' (ambientGenericPoint '' (c.support : Set _))).Finite :=
    f.finite_preimage (c.support.finite_toSet.image ambientGenericPoint)
  apply (hs.image (pointSupport X)).subset
  intro W hW
  have hc : c (pointSupport Y (f.base (ambientGenericPoint W))) ≠ 0 :=
    left_ne_zero_of_mul hW
  refine ⟨ambientGenericPoint W, ?_, pointSupport_ambientGenericPoint W⟩
  exact ⟨pointSupport Y (f.base (ambientGenericPoint W)),
    Finsupp.mem_support_iff.mpr hc, ambientGenericPoint_pointSupport Y _⟩

/-- The cycle map given by the local multiplicities of the finite fibers. -/
def finiteFiberPullback (R : Type v) [Semiring R] [IsFinite f] :
    Cycles Y R →ₗ[R] Cycles X R where
  toFun c := Finsupp.ofSupportFinite
    (fun W ↦ c (pointSupport Y (f.base (ambientGenericPoint W))) *
      (finiteFiberMultiplicity f (ambientGenericPoint W) : R))
    (finiteFiberPullback_support_finite f R c)
  map_add' c d := by ext W; exact add_mul _ _ _
  map_smul' r c := by ext W; exact mul_assoc _ _ _

/-- Pullback uses the original support and the actual local fiber length. -/
@[simp]
theorem finiteFiberPullback_apply (R : Type v) [Semiring R] [IsFinite f]
    (c : Cycles Y R) (W : IntegralClosedSubscheme X) :
    finiteFiberPullback f R c W =
      c (pointSupport Y (f.base (ambientGenericPoint W))) *
        (finiteFiberMultiplicity f (ambientGenericPoint W) : R) := rfl

/-- The point coefficient is pulled back with its actual fiber multiplicity. -/
@[simp]
theorem finiteFiberPullback_apply_pointSupport (R : Type v) [Semiring R] [IsFinite f]
    (c : Cycles Y R) (x : X) :
    finiteFiberPullback f R c (pointSupport X x) =
      c (pointSupport Y (f.base x)) * (finiteFiberMultiplicity f x : R) := by
  simp only [finiteFiberPullback_apply, ambientGenericPoint_pointSupport]

end

end HodgeConjecture.SchemeCycles
