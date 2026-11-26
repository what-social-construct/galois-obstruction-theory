module

public import GaloisObstructionTheory.Hodge.SheafCohomology.AffineCollisionSheafProjector
public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionPushforwardPreservesEpis
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtalePullbackAdjunction
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtalePushforwardCohomology
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtalePushforwardUnderlying
public import Mathlib.CategoryTheory.Abelian.Exact

public section

/-!
# The all-degree finite pushforward comparison for the affine collision

The finite product on geometric stalks gives preservation of epimorphisms.
The étale adjunction gives preservation of kernels and identifies cohomology
on the collision with cohomology on the base after pushforward.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

local notation "S" => Spec (CommRingCat.of K)
local notation "Y" => Spec (CommRingCat.of (CollisionAlgebra K L))
local notation "p" => affineCollisionMap K (CollisionAlgebra K L)
local notation "pushAb" => Scheme.etalePushforward (p) AddCommGrpCat

/-- The finite collision pushforward of abelian sheaves is exact. -/
instance collisionAbelianPushforward_preservesHomology :
    (Scheme.etalePushforward (p) AddCommGrpCat.{u}).PreservesHomology := by
  let := collisionPushforward_preservesEpimorphisms K L
  exact Functor.preservesHomology_of_preservesEpis_and_kernels (pushAb)

instance collisionAbelianPushforward_preservesFiniteColimits :
    PreservesFiniteColimits (Scheme.etalePushforward (p) AddCommGrpCat.{u}) :=
  Functor.preservesFiniteColimits_of_preservesHomology (pushAb)

/-- Étale cohomology on the collision identifies naturally with cohomology
of its finite pushforward on the base field, in every degree. -/
def collisionAbelianCohomologyPushforwardIso (n : ℕ) :
    etaleCohomologyFunctor (Y) n ≅ (pushAb) ⋙ etaleCohomologyFunctor (S) n :=
  etaleCohomologyPushforwardIso (p) n

variable (R : Type u) [CommRing R]

/-- The same natural comparison computes cohomology of the underlying
abelian sheaves of collision module sheaves. -/
def collisionModuleCohomologyPushforwardIso (n : ℕ) :
    etaleModuleCohomologyFunctor (Y) R n ≅
      Scheme.etalePushforward (p) (ModuleCat.{u} R) ⋙ etaleModuleCohomologyFunctor (S) R n := by
  let underlying (Z : Scheme.{u}) := sheafCompose Z.smallEtaleTopology
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  let pushAbelian := Scheme.etalePushforward (p) AddCommGrpCat.{u}
  let pushModule := Scheme.etalePushforward (p) (ModuleCat.{u} R)
  let baseCohomology := etaleCohomologyFunctor (S) n
  exact Functor.isoWhiskerLeft (underlying (Y)) (collisionAbelianCohomologyPushforwardIso K L n) ≪≫
    (Functor.associator (underlying (Y)) pushAbelian baseCohomology).symm ≪≫
    Functor.isoWhiskerRight (etalePushforwardUnderlyingAbelianIso (p) R).symm baseCohomology ≪≫
    Functor.associator pushModule (underlying (S)) baseCohomology

/-- Naturality of the finite pushforward comparison intertwines the maps
on cohomology induced by the actual clopen diagonal projector. -/
theorem collisionModuleCohomologyPushforward_projector_square (n : ℕ)
    (F : Sheaf (Scheme.smallEtaleTopology (Spec (CommRingCat.of (CollisionAlgebra K L))))
      (ModuleCat.{u} R)) :
    (etaleModuleCohomologyFunctor (Y) R n).map (affineCollisionEtaleSheafProjector K L F) ≫
        (collisionModuleCohomologyPushforwardIso K L R n).hom.app F =
      (collisionModuleCohomologyPushforwardIso K L R n).hom.app F ≫
        (etaleModuleCohomologyFunctor (S) R n).map
          ((Scheme.etalePushforward (p) (ModuleCat.{u} R)).map
            (affineCollisionEtaleSheafProjector K L F)) :=
  (collisionModuleCohomologyPushforwardIso K L R n).hom.naturality
    (affineCollisionEtaleSheafProjector K L F)

end

end HodgeConjecture
