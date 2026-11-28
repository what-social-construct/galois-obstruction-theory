module

public import AffineK0.Comparison
public import AffineK0.SheafPullPush
public import GaloisObstructionTheory.Hodge.Realization.Chow.ClopenProjectiveComplex

@[expose] public section

/-!
# The clopen action on perfect sheaf representatives

On a reassembled complex we apply sheaf pullback and pushforward along the
clopen inclusion to each term. The affine sheafification comparison identifies
this complex with the sheafification of the bounded projective pull-push over
the coordinate ring. Its actual sheaf class therefore realizes the action on
the Grothendieck group.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HodgeConjecture.AffineK0

open AlgebraicGeometry CategoryTheory
open Stacks.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

noncomputable section

universe u
attribute [local instance 10000] HasDerivedCategory.standard

variable (A : Type u) [CommRing A]
local notation "RA" => CommRingCat.of A
local notation "Y" => Spec (CommRingCat.of A)

/-- The cochain complex formed with the geometric pullback and pushforward of sheaves. -/
def geometricPullPushComplex (e : A) (Q : CochainComplex (ModuleCat.{u} A) ℤ) :
    CochainComplex (Y).Modules ℤ :=
  (((tilde.functor RA ⋙ Scheme.Modules.pullback (clopenInclusion A e)) ⋙
    Scheme.Modules.pushforward (clopenInclusion A e)).mapHomologicalComplex (.up ℤ)).obj Q

/-- The geometric complex represents the derived sheafification of its affine pull-push. -/
def geometricPullPushDerivedIso (e : A) (Q : CochainComplex (ModuleCat.{u} A) ℤ) :
    DerivedCategory.Q.obj (geometricPullPushComplex A e Q) ≅
      (tilde.functor RA).mapDerivedCategory.obj
        (DerivedCategory.Q.obj (ClopenProjectiveComplex.pullPush A e Q)) :=
  DerivedCategory.Q.mapIso (clopenCochainPullPushIso A e Q) ≪≫
    ((tilde.functor RA).mapDerivedCategoryFactors.app (ClopenProjectiveComplex.pullPush A e Q)).symm

variable [IsArtinianRing A] [_root_.IsReduced A]

/-- Apply the clopen sheaf operations to a given reassembled perfect representative. -/
def geometricPullPushRepresentative (e : A) (he : IsIdempotentElem e)
    (F : ResiduePerfectK0.Family (fun x : Y ↦ ↥((Y).residueField x))) : PerfectDerivedCategory Y := by
  let Q := ResidueComplexReassembly.product A (fun y ↦ (F y).complex)
  let P := ClopenProjectiveComplex.pullPush A e Q
  refine ⟨DerivedCategory.Q.obj (geometricPullPushComplex A e Q), ?_⟩
  apply Stacks.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (X := (Y).toRingedSpace)
    (geometricPullPushDerivedIso A e Q).symm
  apply (AlgebraicGeometry.isPerfect_tilde_iff (R := RA) (DerivedCategory.Q.obj P)).mpr
  obtain ⟨a, b, ha, hb, hfin, _⟩ := ResidueComplexReassembly.product_strict_bounds_finite_projective A F
  obtain ⟨hpa, hpb⟩ := ClopenProjectiveComplex.pullPush_bounds A e Q a b ha hb
  obtain ⟨hf, hp⟩ := ClopenProjectiveComplex.pullPush_finite_projective A e he Q hfin
  exact ⟨P, a, b, hpa, hpb, hf, hp, ⟨Iso.refl _⟩⟩

/-- At every point the action on the sheaf Grothendieck group restricts Euler rank
to the image of the clopen inclusion. -/
theorem schemeRankEquiv_clopen (e : A) (he : IsIdempotentElem e)
    (z : Pretriangulated.K0 (PerfectDerivedCategory Y)) (x : Y) :
    schemeRankEquiv A (schemeClopenAction A e he z) x =
      (clopenSupport A e).indicator (schemeRankEquiv A z) x := by
  change ringRankEquiv A (affineEulerEquiv A ((affineEulerEquiv A).symm _)) x = _
  rw [AddEquiv.apply_symm_apply]
  exact ringRankEquiv_clopen A e he (affineEulerEquiv A z) x

/-- The action on a perfect sheaf represented by a bounded projective complex agrees
with geometric pull-push of that representative. -/
theorem schemeClopenAction_cls_of_boundedRepresentative (e : A) (he : IsIdempotentElem e)
    (K K' : PerfectDerivedCategory Y) (M : DerivedCategory (ModuleCat.{u} A))
    (Q : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ)
    (ha : Q.IsStrictlyGE a) (hb : Q.IsStrictlyLE b)
    (hfinite : ∀ i, Module.Finite A (Q.X i)) (hprojective : ∀ i, Module.Projective A (Q.X i))
    (hM : Nonempty (M ≅ DerivedCategory.Q.obj Q))
    (hK : Nonempty (K.obj ≅ (tilde.functor RA).mapDerivedCategory.obj M))
    (hK' : Nonempty (K'.obj ≅ DerivedCategory.Q.obj (geometricPullPushComplex A e Q))) :
    schemeClopenAction A e he (Pretriangulated.K0.cls K) = Pretriangulated.K0.cls K' := by
  let P := ClopenProjectiveComplex.pullPush A e Q
  obtain ⟨hpa, hpb⟩ := ClopenProjectiveComplex.pullPush_bounds A e Q a b ha hb
  obtain ⟨hf, hp⟩ := ClopenProjectiveComplex.pullPush_finite_projective A e he Q hfinite
  obtain ⟨i⟩ := hK'
  apply (schemeRankEquiv A).injective
  funext x
  have hclass := schemeRankEquiv_cls A K' (DerivedCategory.Q.obj P) P a b hpa hpb hf hp
    ⟨Iso.refl _⟩ ⟨i ≪≫ geometricPullPushDerivedIso A e Q⟩ x
  rw [hclass, ClopenProjectiveComplex.eulerSum_pullPush A e he Q, schemeRankEquiv_clopen]
  by_cases hx : affineResidueEvaluation A x e = 1
  · have hx' : x ∈ clopenSupport A e := hx
    rw [Set.indicator_of_mem hx', ite_eq_left hx]
    exact schemeRankEquiv_cls A K M Q a b ha hb hfinite hprojective hM hK x
  · have hx' : x ∉ clopenSupport A e := hx
    rw [Set.indicator_of_notMem hx', ite_eq_right hx]

/-- The clopen operation sends a reassembled generator to the class of its actual
sheaf pullback followed by pushforward. -/
theorem schemeClopenAction_cls_sheafifiedReassembly (e : A) (he : IsIdempotentElem e)
    (F : ResiduePerfectK0.Family (fun x : Y ↦ ↥((Y).residueField x))) :
    schemeClopenAction A e he (Pretriangulated.K0.cls (sheafifiedReassembly A F)) =
      Pretriangulated.K0.cls (geometricPullPushRepresentative A e he F) := by
  let Q := ResidueComplexReassembly.product A (fun y ↦ (F y).complex)
  obtain ⟨a, b, ha, hb, hf, hp⟩ := ResidueComplexReassembly.product_strict_bounds_finite_projective A F
  exact schemeClopenAction_cls_of_boundedRepresentative A e he
    (sheafifiedReassembly A F) (geometricPullPushRepresentative A e he F)
    (DerivedCategory.Q.obj Q) Q a b ha hb hf hp ⟨Iso.refl _⟩ ⟨Iso.refl _⟩ ⟨Iso.refl _⟩

/-- The geometric values on reassembled sheaves determine the clopen endomorphism uniquely. -/
theorem schemeClopenAction_unique (e : A) (he : IsIdempotentElem e)
    (f : Pretriangulated.K0 (PerfectDerivedCategory Y) →+
      Pretriangulated.K0 (PerfectDerivedCategory Y))
    (hf : ∀ F : ResiduePerfectK0.Family (fun x : Y ↦ ↥((Y).residueField x)),
      f (Pretriangulated.K0.cls (sheafifiedReassembly A F)) =
        Pretriangulated.K0.cls (geometricPullPushRepresentative A e he F)) :
    f = schemeClopenAction A e he :=
  hom_ext_sheafifiedReassembly A fun F ↦
    (hf F).trans (schemeClopenAction_cls_sheafifiedReassembly A e he F).symm

end

end HodgeConjecture.AffineK0
