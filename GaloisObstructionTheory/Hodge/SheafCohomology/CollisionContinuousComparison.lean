module

public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionContinuousCohomology
public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionPushforwardCohomology
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleContinuousComparison
import all GaloisObstructionTheory.Hodge.SheafCohomology.CollisionContinuousCohomology

public section

/-!
# The étale–Galois cohomology square of the collision

Compose the finite pushforward comparison with the natural comparison
over the base field. Its naturality gives the diagonal projector square.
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
local notation "U" => (forget₂ (TopModuleCat R) (ModuleCat R) ⋙ forget₂ (ModuleCat R) AddCommGrpCat)

/-- Natural comparison from étale cohomology of the collision to the
underlying abelian group of continuous Galois cohomology of its stalk. -/
def collisionEtaleContinuousComparisonIso (n : ℕ) :
    etaleModuleCohomologyFunctor (Y) R n ≅ collisionContinuousCohomology K L R n ⋙ (U) := by
  let push := Scheme.etalePushforward (p) (ModuleCat.{u} R)
  let H := fieldEtaleContinuousCohomology K R n
  change _ ≅ (push ⋙ H) ⋙ (U)
  exact collisionModuleCohomologyPushforwardIso K L R n ≪≫
    Functor.isoWhiskerLeft push (fieldEtaleContinuousComparisonIso K R n) ≪≫
    (Functor.associator push H (U)).symm

/-- The comparison intertwines the two diagonal projectors in every degree. -/
theorem collisionEtaleContinuousComparisonIso_projector_square (n : ℕ)
    (F : Sheaf (Y).smallEtaleTopology (ModuleCat.{u} R)) :
    (etaleModuleCohomologyFunctor (Y) R n).map (affineCollisionEtaleSheafProjector K L F) ≫
        (collisionEtaleContinuousComparisonIso K L R n).hom.app F =
      (collisionEtaleContinuousComparisonIso K L R n).hom.app F ≫
        (U).map (collisionContinuousCohomologyProjector K L R n F) :=
  (collisionEtaleContinuousComparisonIso K L R n).hom.naturality
    (affineCollisionEtaleSheafProjector K L F)

end

end HodgeConjecture
