module

public import GaloisObstructionTheory.Hodge.Realization.Chow.ClosedPointDetection
public import GaloisObstructionTheory.Hodge.Realization.Chow.CollisionArtinComparison
import Mathlib.Util.AssertNoSorry

public section

/-!
# Closed-point intersection tests for the action on collision sheets

For the correspondence scheme of a finite separable collision, two rational
correspondences have the same matrix exactly when all closed-point
intersection degrees of their difference vanish (manuscript Theorem 5.3).
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitChowCorrespondence

open AlgebraicGeometry CollisionIdeals ZeroDimensionalChow
open scoped CollisionIdeals Classical

noncomputable section

universe u

variable (K L N : Type u) [Field K] [Field L] [Field N] [Algebra K L] [Algebra K N]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [FiniteDimensional K N] [IsGalois K N]

local notation "C" => CollisionAlgebra K L
local notation "A" => CollisionAlgebra K C
local notation "W" => Spec (CommRingCat.of A)
local notation "πW" => Spec.map (CommRingCat.ofHom (algebraMap K A))

local instance : DiscreteTopology W := by
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  exact inferInstanceAs (DiscreteTopology (PrimeSpectrum A))

local instance : IsFinite πW :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

/-- Intersect the difference with each closed point over the original
field and take its degree. The resulting tests detect equality of the
actions on every geometric sheet. -/
theorem collisionSheetAction_eq_iff_pointIntersectionDegrees_vanish (ι : L →ₐ[K] N)
    (a b : Chow W ℚ) :
    collisionChowSheetActionEquiv K L N ι a = collisionChowSheetActionEquiv K L N ι b ↔
      ∀ w : W, pointIntersectionDegree πW (a - b) w = 0 := by
  rw [(collisionChowSheetActionEquiv K L N ι).injective.eq_iff]
  apply eq_iff_forall_pointIntersectionDegree_eq_zero
  let e := galoisEquivariantEvaluationEquiv (collisionCorrespondenceEvaluation K L N)
    (collisionCorrespondenceEvaluation_equivariant K L N)
    (splitCollisionCorrespondenceEquiv K L N ι) (splitCollisionCorrespondenceEquiv_tmul K L N ι)
  exact galois_residueDegree_pos K N _ e

-- These checks include the split projection squares used in convolution.
assert_no_sorry collisionChowInvariantMatrixEquiv_zeroChowComp
assert_no_sorry collisionChowInvariantMatrixEquiv_diagonal
assert_no_sorry collisionChowInvariantMatrixEquiv_partialDiagonal
assert_no_sorry collisionChowInvariantMatrixEquiv_residualDiagonal
assert_no_sorry collisionSheetAction_eq_iff_pointIntersectionDegrees_vanish

end

end HodgeConjecture.SplitChowCorrespondence
