import HodgeDiagonal.AffineEvaluation
import HodgeDiagonal.Collision
import GaloisObstructionTheory.Hodge.Realization.Hodge.CollisionDegreeZero

/-!
# Absolute degree-zero Hodge cohomology of the collision algebra

The universal pair represents the square of the field functor. Since the
collision algebra is formally unramified, ordinary evaluation at that pair
identifies absolute degree-zero Hodge cohomology with the collision algebra.
-/

noncomputable section

open CategoryTheory New.Variety
open scoped MonoidalCategory

namespace HodgeConjecture.HodgeDiagonal

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [Algebra.IsSeparable K L]

local notation "X" => fieldPoints K L
local notation "C" => CollisionAlgebra K L
local notation "Cₖ" => CommAlgCat.of K (CollisionAlgebra K L)

/-- Ordinary evaluation at the universal collision pair is an additive equivalence. -/
def collisionAbsoluteHodgeZeroEquiv : HodgeH (freeAb.obj (X ⊗ X)) 0 ≃+ C := by
  let : Algebra.FormallyUnramified K C := CollisionDegreeZero.formallyUnramified K L
  exact representedHodgeZeroEquiv Cₖ (collisionPointsIso K L)

@[simp]
theorem collisionAbsoluteHodgeZeroEquiv_apply (ξ : HodgeH (freeAb.obj (X ⊗ X)) 0) :
    collisionAbsoluteHodgeZeroEquiv K L ξ = collisionAbsoluteEvaluation K L ξ := by
  let : Algebra.FormallyUnramified K C := CollisionDegreeZero.formallyUnramified K L
  exact (representedHodgeZeroEquiv_apply Cₖ (collisionPointsIso K L) ξ).trans
    (congrArg (evaluate ξ) ((X ⊗ X).map_id_apply Cₖ (universalCollisionPair K L)))

end HodgeConjecture.HodgeDiagonal
