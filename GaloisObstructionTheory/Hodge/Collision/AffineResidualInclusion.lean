module

public import GaloisObstructionTheory.Hodge.SheafCohomology.AffineCollisionSheafProjector

@[expose] public section

/-!
# Finiteness of the affine collision residual inclusion

The residual inclusion in tensor-spectrum coordinates is a closed
immersion because it is the transport of the clopen residual inclusion
along the affine self-collision isomorphism.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- The transported residual inclusion is a closed immersion, hence finite. -/
instance affineCollisionSpecResidualInclusion_isClosedImmersion :
    IsClosedImmersion (affineCollisionSpecResidualInclusion K L) := by
  unfold affineCollisionSpecResidualInclusion
  infer_instance

/-- A finite collision spectrum has finitely many residual points. -/
theorem affineCollisionSpecResidual_finite
    [Finite (Spec (CommRingCat.of (CollisionAlgebra K L)))] :
    Finite (finiteSeparableCollisionEtaleDecomposition K L).offDiagonal :=
  Finite.of_injective (affineCollisionSpecResidualInclusion K L)
    (affineCollisionSpecResidualInclusion K L).isOpenEmbedding.injective

end HodgeConjecture
