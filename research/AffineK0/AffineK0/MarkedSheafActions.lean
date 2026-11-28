module

public import AffineK0.Clopen
public import AffineK0.SheafPullPush

@[expose] public section

/-!
# The two marked clopen inclusions

Open immersions with the same image induce isomorphic restriction and
pushforward composites. This identifies the quotient model of a clopen
with the diagonal and residual maps of the collision scheme itself.
-/

namespace HodgeConjecture.AffineK0

open AlgebraicGeometry CategoryTheory Scheme.Modules

noncomputable section

universe u
variable {U V X : Scheme.{u}}

/-- Pushforward along an isomorphism of schemes is an equivalence. -/
def pushforwardEquivOfIso (i : U ≅ V) : U.Modules ≌ V.Modules :=
  CategoryTheory.Equivalence.mk (pushforward i.hom) (pushforward i.inv)
    ((pushforwardComp i.hom i.inv) ≪≫ pushforwardCongr i.hom_inv_id ≪≫ pushforwardId U).symm
    ((pushforwardComp i.inv i.hom) ≪≫ pushforwardCongr i.inv_hom_id ≪≫ pushforwardId V)

/-- Pull-push is unchanged after composing an inclusion with an isomorphism. -/
def pullPushAlongIso (i : U ≅ V) (g : V ⟶ X) :
    pullback (i.hom ≫ g) ⋙ pushforward (i.hom ≫ g) ≅ pullback g ⋙ pushforward g := by
  letI : (pushforward i.hom).IsEquivalence := (pushforwardEquivOfIso i).isEquivalence_functor
  let cancel : pullback i.hom ⋙ pushforward i.hom ≅ 𝟭 _ :=
    (asIso (pullbackPushforwardAdjunction i.hom).unit).symm
  exact Functor.isoWhiskerRight (pullbackComp i.hom g).symm _ ≪≫
    Functor.isoWhiskerLeft _ (pushforwardComp i.hom g).symm ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight cancel _ ≪≫ Functor.leftUnitor _)

/-- Restricting and pushing forward along open immersions with equal image
gives naturally isomorphic functors on sheaves of modules. -/
def sheafPullPushIsoOfRangeEq (j : U ⟶ X) (g : V ⟶ X) [IsOpenImmersion j] [IsOpenImmersion g]
    (h : Set.range j = Set.range g) :
    pullback j ⋙ pushforward j ≅ pullback g ⋙ pushforward g := by
  let i := IsOpenImmersion.isoOfRangeEq j g h
  have hi : i.hom ≫ g = j := IsOpenImmersion.isoOfRangeEq_hom_fac j g h
  exact eqToIso (congrArg (fun f : U ⟶ X ↦ pullback f ⋙ pushforward f) hi.symm) ≪≫
    pullPushAlongIso i g

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L]
local notation "C" => CollisionAlgebra K L
local notation "eΔ" => finiteSeparableDiagonalIdempotent K L
local notation "jΔ" => affineCollisionSpecDiagonalInclusion K L
local notation "jR" => affineCollisionSpecResidualInclusion K L

/-- The quotient clopen computes pull-push along the actual diagonal inclusion. -/
def diagonalSheafPullPushIso :
    pullback (jΔ) ⋙ pushforward (jΔ) ≅
      pullback (clopenInclusion C eΔ) ⋙ pushforward (clopenInclusion C eΔ) := by
  let := clopenInclusion_isOpenImmersion C eΔ (finiteSeparableDiagonalIdempotent_isIdempotent K L)
  apply sheafPullPushIsoOfRangeEq
  ext x
  rw [mem_range_clopenInclusion_iff C eΔ (finiteSeparableDiagonalIdempotent_isIdempotent K L)]
  exact Set.ext_iff.mp (clopenSupport_diagonal K L).symm x

/-- The complementary quotient computes pull-push along the actual residual inclusion. -/
def residualSheafPullPushIso :
    pullback (jR) ⋙ pushforward (jR) ≅
      pullback (clopenInclusion C (1 - eΔ)) ⋙ pushforward (clopenInclusion C (1 - eΔ)) := by
  let := clopenInclusion_isOpenImmersion C (1 - eΔ) (finiteSeparableDiagonalIdempotent_isIdempotent K L).one_sub
  apply sheafPullPushIsoOfRangeEq
  ext x
  rw [mem_range_clopenInclusion_iff C (1 - eΔ) (finiteSeparableDiagonalIdempotent_isIdempotent K L).one_sub]
  exact Set.ext_iff.mp (clopenSupport_residual K L).symm x

end
end HodgeConjecture.AffineK0
