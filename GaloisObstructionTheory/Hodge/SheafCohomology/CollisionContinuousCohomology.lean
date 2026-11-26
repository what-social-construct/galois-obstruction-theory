module

public import GaloisObstructionTheory.Hodge.SheafCohomology.AffineCollisionSheafProjector
public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionPushforwardStalk
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleStalkContinuity

public section

/-!
# The marked continuous Galois cohomology of the collision stalk

The clopen projector on the collision acts on the continuous homogeneous
cochains of the finite pushforward stalk, and hence on its cohomology.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

variable (K L R : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [CommRing R]

local notation "Y" => Spec (CommRingCat.of (CollisionAlgebra K L))
local notation "p" => affineCollisionMap K (CollisionAlgebra K L)
local notation "Sh" => Sheaf (Scheme.smallEtaleTopology (Y)) (ModuleCat R)

theorem affineCollisionEtaleSheafProjector_idempotent (F : Sh) :
    affineCollisionEtaleSheafProjector K L F ≫ affineCollisionEtaleSheafProjector K L F =
      affineCollisionEtaleSheafProjector K L F := by
  unfold affineCollisionEtaleSheafProjector
  exact sheafRestrictionProjector_idempotent F _ _ _

variable [TopologicalSpace R] [DiscreteTopology R]

/-- Continuous absolute Galois cochains of the actual finite pushforward stalk. -/
def collisionContinuousCochains : Sh ⥤ CochainComplex (TopModuleCat.{u} R) ℕ :=
  Scheme.etalePushforward (p) (ModuleCat.{u} R) ⋙ fieldEtaleContinuousCochains K R

/-- Continuous cohomology of the actual finite pushforward stalk. -/
def collisionContinuousCohomology (n : ℕ) : Sh ⥤ TopModuleCat.{u} R :=
  Scheme.etalePushforward (p) (ModuleCat.{u} R) ⋙ fieldEtaleContinuousCohomology K R n

/-- The clopen diagonal induces an idempotent on continuous cochains. -/
theorem collisionContinuousCochains_projector_idempotent (F : Sh) :
    (collisionContinuousCochains K L R).map (affineCollisionEtaleSheafProjector K L F) ≫
        (collisionContinuousCochains K L R).map (affineCollisionEtaleSheafProjector K L F) =
      (collisionContinuousCochains K L R).map (affineCollisionEtaleSheafProjector K L F) := by
  rw [← CategoryTheory.Functor.map_comp, affineCollisionEtaleSheafProjector_idempotent]

/-- The morphism on continuous cohomology induced by the clopen diagonal projector. -/
def collisionContinuousCohomologyProjector (n : ℕ) (F : Sh) :
    (collisionContinuousCohomology K L R n).obj F ⟶
      (collisionContinuousCohomology K L R n).obj F :=
  (collisionContinuousCohomology K L R n).map (affineCollisionEtaleSheafProjector K L F)

/-- The induced diagonal morphism is idempotent in every degree. -/
theorem collisionContinuousCohomologyProjector_idempotent (n : ℕ) (F : Sh) :
    collisionContinuousCohomologyProjector K L R n F ≫
        collisionContinuousCohomologyProjector K L R n F =
      collisionContinuousCohomologyProjector K L R n F := by
  unfold collisionContinuousCohomologyProjector
  rw [← CategoryTheory.Functor.map_comp, affineCollisionEtaleSheafProjector_idempotent]

end

end HodgeConjecture
