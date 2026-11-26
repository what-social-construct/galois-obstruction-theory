module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleLocalization
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Limits

@[expose] public section

/-!
# Pullback along an étale morphism

Restriction to the slice and localization of the small étale site define
the pullback. The adjunction on the slice gives its right adjoint, and
limits on sheaves are computed on the underlying presheaves.
-/

set_option autoImplicit false

namespace AlgebraicGeometry.Scheme

open CategoryTheory CategoryTheory.Limits

universe u v w

noncomputable section

variable {U S : Scheme.{u}} (f : U ⟶ S) [AlgebraicGeometry.Etale f]
  (A : Type w) [Category.{v} A]

/-- Pullback of a sheaf along an étale morphism by restriction to its localized site. -/
def etalePullback : Sheaf S.smallEtaleTopology A ⥤ Sheaf U.smallEtaleTopology A :=
  S.smallEtaleTopology.overPullback A (Etale.mk f) ⋙ (etaleLocalizationSheafEquiv f A).inverse

/-- This pullback is left adjoint to the pushforward defined by the product on the slice. -/
def etalePullbackPushforwardAdj : etalePullback f A ⊣ etalePushforward f A :=
  ((Over.forgetAdjStar (Etale.mk f)).sheafPushforwardContinuous (E := A)
    (S.smallEtaleTopology.over (Etale.mk f)) S.smallEtaleTopology).comp
    (etaleLocalizationSheafEquiv f A).symm.toAdjunction

instance etalePullback_isLeftAdjoint : (etalePullback f A).IsLeftAdjoint :=
  (etalePullbackPushforwardAdj f A).isLeftAdjoint

instance etalePushforward_isRightAdjoint : (etalePushforward f A).IsRightAdjoint :=
  (etalePullbackPushforwardAdj f A).isRightAdjoint

instance etalePullback_preservesFiniteLimits [HasFiniteLimits A] :
    PreservesFiniteLimits (etalePullback f A) := by
  let J := S.smallEtaleTopology
  let V := Etale.mk f
  let L := J.overPullback A V
  let I := sheafToPresheaf (J.over V) A
  have : PreservesFiniteLimits (L ⋙ I) :=
    preservesFiniteLimits_of_natIso
      ((Over.forget V).sheafPushforwardContinuousCompSheafToPresheafIso A (J.over V) J).symm
  have : PreservesFiniteLimits L := preservesFiniteLimits_of_reflects_of_preserves L I
  change PreservesFiniteLimits (L ⋙ (etaleLocalizationSheafEquiv f A).inverse)
  infer_instance

variable [Abelian A] [HasSheafify S.smallEtaleTopology A] [HasSheafify U.smallEtaleTopology A]

instance etalePullback_additive : (etalePullback f A).Additive :=
  Functor.additive_of_preserves_binary_products _

instance etalePushforward_additive : (etalePushforward f A).Additive :=
  Functor.additive_of_preserves_binary_products _

end

end AlgebraicGeometry.Scheme
