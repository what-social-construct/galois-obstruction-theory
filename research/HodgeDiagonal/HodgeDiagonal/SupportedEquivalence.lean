import HodgeDiagonal.CollisionEquivalence
import HodgeDiagonal.RelativeEvaluation
import HodgeDiagonal.ResidualPoints

/-!
# Relative degree-zero Hodge cohomology of the collision space

The inclusion of the omitted open corresponds to the quotient of the
collision algebra by the residual ideal. Thus evaluation of a relative class
at the universal pair takes values exactly in the functions supported on the
diagonal.
-/

noncomputable section

open CategoryTheory New.Variety
open scoped MonoidalCategory

namespace HodgeConjecture.HodgeDiagonal

private theorem pointMap_subfunctor_inclusion {k : Type} [Field k] {X : CommAlg k ⥤ Type 1}
    {C R : CommAlg k} (U : Subfunctor X) (q : C ⟶ R) (z : X.obj C)
    (s : U.toFunctor.obj R) (hs : s.val = X.map q z) : pointMap s ≫ U.ι = reprMap q ≫ pointMap z := by
  apply NatTrans.ext
  funext B
  apply ConcreteCategory.hom_ext
  intro p
  change X.map p.down s.val = X.map (q ≫ p.down) z
  rw [hs]
  exact (X.map_comp_apply q p.down z).symm

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

local notation "X" => fieldPoints K L
local notation "C" => CollisionAlgebra K L
local notation "Cₖ" => CommAlgCat.of K (CollisionAlgebra K L)
local notation "I" => collisionOffDiagonalIdeal K L
local notation "Rₖ" => CommAlgCat.of K (C ⧸ I)
local notation "q" => Ideal.Quotient.mkₐ K I

set_option backward.isDefEq.respectTransparency false in
/-- The residual representing point is induced by the coordinate quotient.
Consequently the inclusion of the represented open is the map of point
functors corresponding to that quotient. -/
theorem residualPointsIso_inclusion :
    (residualPointsIso K L).hom ≫ (offDiagonal X).ι =
      (@reprMap (CommAlg K) _ Cₖ Rₖ (CommAlgCat.ofHom q)) ≫ (collisionPointsIso K L).hom := by
  change pointMap (residualUniversalPoint K L) ≫ (offDiagonal X).ι =
    (@reprMap (CommAlg K) _ Cₖ Rₖ (CommAlgCat.ofHom q)) ≫ pointMap (universalCollisionPair K L)
  exact pointMap_subfunctor_inclusion _ _ _ _ rfl

/-- Evaluation identifies supported classes with the additive group of
functions vanishing on the represented residual complement. -/
def collisionSupportedHodgeZeroEquiv :
    HodgeH (relFreeAb (offDiagonal X)) 0 ≃+ SupportedDiagonalFunctions.diagonalSupport K L := by
  let : Algebra.FormallyUnramified K C := CollisionDegreeZero.formallyUnramified K L
  let : Algebra.FormallyUnramified K (C ⧸ I) := inferInstance
  exact representedRelativeHodgeZeroEquivKer Cₖ Rₖ (offDiagonal X) (CommAlgCat.ofHom q)
    (collisionPointsIso K L) (residualPointsIso K L) (residualPointsIso_inclusion K L)

/-- The relative isomorphism is the supported evaluation at the universal pair. -/
@[simp] theorem collisionSupportedHodgeZeroEquiv_apply
    (δ : HodgeH (relFreeAb (offDiagonal X)) 0) :
    collisionSupportedHodgeZeroEquiv K L δ = collisionSupportedEvaluation K L δ := by
  apply Subtype.ext
  change collisionAbsoluteHodgeZeroEquiv K L (HodgeH.map (relFreeAb.π (offDiagonal X)) δ) = _
  rw [collisionAbsoluteHodgeZeroEquiv_apply, collision_forget_square]

end HodgeConjecture.HodgeDiagonal
