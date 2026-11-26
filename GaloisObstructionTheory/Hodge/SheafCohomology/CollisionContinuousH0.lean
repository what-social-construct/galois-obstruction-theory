module

public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionContinuousCohomology
public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionPushforwardCohomology
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleContinuousH0
import all GaloisObstructionTheory.Hodge.SheafCohomology.CollisionContinuousCohomology
import all GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleStalkRepresentation

public section

/-!
# The degree-zero comparison for the collision

The composition of the finite pushforward comparison and the field
comparison identifies étale and continuous cohomology in degree zero.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

variable (K L R : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [CommRing R]
  [TopologicalSpace R] [DiscreteTopology R]

local notation "Y" => Spec (CommRingCat.of (CollisionAlgebra K L))
local notation "p" => affineCollisionMap K (CollisionAlgebra K L)
local notation "push" => Scheme.etalePushforward (p) (ModuleCat R)
local notation "H" => etaleModuleCohomologyFunctor (Y) R 0

/-- Étale degree-zero cohomology on the collision identifies with continuous
degree-zero cohomology of its finite pushforward stalk. -/
def collisionEtaleContinuousH0Equiv (F : Sheaf (Y).smallEtaleTopology (ModuleCat.{u} R)) :
    (H).obj F ≃+ (collisionContinuousCohomology K L R 0).obj F := by
  change _ ≃+ (fieldEtaleContinuousCohomology K R 0).obj ((push).obj F)
  exact ((collisionModuleCohomologyPushforwardIso K L R 0).app F).addCommGroupIsoToAddEquiv.trans
    (fieldEtaleContinuousH0Equiv K R ((push).obj F))

theorem collisionEtaleContinuousH0Equiv_naturality
    {F F' : Sheaf (Y).smallEtaleTopology (ModuleCat.{u} R)} (a : F ⟶ F')
    (z : (H).obj F) :
    (collisionContinuousCohomology K L R 0).map a (collisionEtaleContinuousH0Equiv K L R F z) =
      collisionEtaleContinuousH0Equiv K L R F' ((H).map a z) := by
  let α := collisionModuleCohomologyPushforwardIso K L R 0
  have h := ConcreteCategory.congr_hom (α.hom.naturality a) z
  simp only [ConcreteCategory.comp_apply, CategoryTheory.Functor.comp_map] at h
  have hβ := fieldEtaleContinuousH0Equiv_naturality K R ((push).map a) (α.hom.app F z)
  exact hβ.trans (congrArg (fieldEtaleContinuousH0Equiv K R ((push).obj F')) h.symm)

/-- The degree-zero comparison intertwines the actual collision projectors. -/
theorem collisionEtaleContinuousH0Equiv_projector_square
    (F : Sheaf (Y).smallEtaleTopology (ModuleCat.{u} R)) (z : (H).obj F) :
    collisionContinuousCohomologyProjector K L R 0 F (collisionEtaleContinuousH0Equiv K L R F z) =
      collisionEtaleContinuousH0Equiv K L R F ((H).map (affineCollisionEtaleSheafProjector K L F) z) :=
  collisionEtaleContinuousH0Equiv_naturality K L R (affineCollisionEtaleSheafProjector K L F) z

end

end HodgeConjecture
