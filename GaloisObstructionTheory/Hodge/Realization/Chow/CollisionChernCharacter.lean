module

public import GaloisObstructionTheory.Hodge.Collision.AffineResidualInclusion
public import GaloisObstructionTheory.Hodge.Realization.Chow.ResidueChernCharacter
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian

@[expose] public section

/-!
# The Chern square on the finite separable collision

For the spectrum of the tensor square, finiteness and discreteness follow
from the Artinian property of its coordinate ring. The canonical diagonal
and residual inclusions act on the residue-field presentation and on ordinary
zero-cycles. Their two Chern cycles add to the original Chern cycle.
-/

set_option autoImplicit false

namespace HodgeConjecture.ResidueChernCharacter

open AlgebraicGeometry

noncomputable section

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

local notation "C" => CollisionAlgebra K L
local notation "Y" => Spec (CommRingCat.of (CollisionAlgebra K L))

local instance : IsArtinianRing C := IsArtinianRing.of_finite K C

/-- The spectrum of the tensor square has finitely many closed points. -/
instance affineCollisionSpec_finite : Finite Y := inferInstanceAs (Finite (PrimeSpectrum C))

/-- The Artinian tensor square has discrete spectrum. -/
instance affineCollisionSpec_discreteTopology : DiscreteTopology Y :=
  inferInstanceAs (DiscreteTopology (PrimeSpectrum C))

variable [Algebra.IsSeparable K L]

local notation "jΔ" => affineCollisionSpecDiagonalInclusion K L
local notation "jR" => affineCollisionSpecResidualInclusion K L

/-- Tensor multiplication is surjective, so the geometric diagonal is a closed immersion. -/
instance affineCollisionSpecDiagonalInclusion_isClosedImmersion : IsClosedImmersion (jΔ) := by
  rw [affineCollisionSpecDiagonalInclusion_eq]
  change IsClosedImmersion (Spec.map (CommRingCat.ofHom (collisionMultiplication K L).toRingHom))
  exact IsClosedImmersion.spec_of_surjective _ (collisionMultiplication_surjective K L)

/-- The Chern square for the diagonal inclusion in the original collision scheme. -/
theorem affineCollision_diagonal (z : ResiduePerfectK0.K0 (residueFields Y)) :
    chernCharacterZero Y (ResiduePerfectK0.clopenProjector (residueFields Y) (Set.range (jΔ)) z) =
      OrdinaryZeroChow.clopenProjector (jΔ) (chernCharacterZero Y z) :=
  chernCharacterZero_clopen (jΔ) z

/-- The Chern square for the residual inclusion in the original collision scheme. -/
theorem affineCollision_residual (z : ResiduePerfectK0.K0 (residueFields Y)) :
    chernCharacterZero Y (ResiduePerfectK0.clopenProjector (residueFields Y) (Set.range (jR)) z) =
      OrdinaryZeroChow.clopenProjector (jR) (chernCharacterZero Y z) :=
  chernCharacterZero_clopen (jR) z

/-- The Chern cycles of the diagonal and residual restrictions sum to the original class. -/
theorem affineCollision_diagonal_add_residual (z : ResiduePerfectK0.K0 (residueFields Y)) :
    chernCharacterZero Y (ResiduePerfectK0.clopenProjector (residueFields Y) (Set.range (jΔ)) z) +
        chernCharacterZero Y (ResiduePerfectK0.clopenProjector (residueFields Y) (Set.range (jR)) z) =
      chernCharacterZero Y z := by
  rw [affineCollision_diagonal, affineCollision_residual]
  exact OrdinaryZeroChow.clopenProjector_add_of_isCompl (jΔ) (jR)
    (affineCollisionSpecRanges_isCompl K L) _

end

end HodgeConjecture.ResidueChernCharacter
