module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleConstantSheaf
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleSplitFamily
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import all GaloisObstructionTheory.Hodge.SheafCohomology.PointFiberComparison
import all Mathlib.CategoryTheory.Sites.Point.Skyscraper

public section

/-!
# Evaluating constant sections at a geometric point

If every nonempty test object over a chosen neighborhood admits a lift
of its chosen point, constant-sheaf sections on that neighborhood are
determined by their germs. The coefficient itself provides the inverse.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HodgeConjecture

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

noncomputable section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) {R : Type w} [CommRing R]
  [HasWeakSheafify J (ModuleCat.{w} R)]
  (M : ModuleCat.{w} R) {W : C} (x : Φ.fiber.obj W)

local notation "P" => Functor.obj (Functor.const Cᵒᵖ) M
local notation "F" => Functor.obj (constantSheaf J (ModuleCat R)) M

/-- The constant-sheaf coefficient attached to the germ of a section. -/
def constantSectionGermMap : (F).obj.obj (op W) ⟶ M :=
  Φ.toPresheafFiber W x (F).obj ≫ (constantSheafFiberIso Φ M).hom

@[reassoc]
theorem toSheafify_constantSectionGermMap :
    (toSheafify J P).app (op W) ≫ constantSectionGermMap Φ M x = 𝟙 M := by
  let e : Φ.presheafFiber.obj (sheafify J P) ≅ Φ.presheafFiber.obj P :=
    (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{w} R)).app P
  change (toSheafify J P).app (op W) ≫ Φ.toPresheafFiber W x (sheafify J P) ≫
    e.hom ≫ (constantPresheafFiberIso Φ M).hom = _
  have he : Φ.presheafFiber.map (toSheafify J P) = e.inv := rfl
  rw [← Φ.toPresheafFiber_naturality_assoc, he, Iso.inv_hom_id_assoc,
    toPresheafFiber_constantPresheafFiberIso_hom]

@[reassoc]
theorem constantSectionGermMap_restrict {V : C} (f : V ⟶ W) (y : Φ.fiber.obj V)
    (hy : Φ.fiber.map f y = x) :
    (F).obj.map f.op ≫ constantSectionGermMap Φ M y = constantSectionGermMap Φ M x := by
  rw [constantSectionGermMap, Φ.toPresheafFiber_w_assoc, hy, constantSectionGermMap]

variable [J.WEqualsLocallyBijective (ModuleCat.{w} R)]

/-- A site condition ensuring that the germ map for a constant sheaf is an
isomorphism on the chosen neighborhood. -/
def constantSectionGermIso
    (h : ∀ {V : C} (f : V ⟶ W),
      (⊥ : Sieve V) ∈ J V ∨ ∃ y : Φ.fiber.obj V, Φ.fiber.map f y = x) :
    (F).obj.obj (op W) ≅ M where
  hom := constantSectionGermMap Φ M x
  inv := (toSheafify J P).app (op W)
  inv_hom_id := toSheafify_constantSectionGermMap Φ M x
  hom_inv_id := by
    let a := toSheafify J P
    let PF := (F).obj ⋙ forget (ModuleCat.{w} R)
    have hs : Presieve.IsSheaf J PF := (isSheaf_iff_isSheaf_of_type J PF).mp
      (Presheaf.isSheaf_comp_of_isSheaf J (F).obj (forget (ModuleCat.{w} R)) (F).property)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    let c := constantSectionGermMap Φ M x s
    change a.app (op W) c = s
    apply (hs.isSeparated _ (Presheaf.imageSieve_mem J a s)).ext
    intro V f hf
    change (F).obj.map f.op (a.app (op W) c) = (F).obj.map f.op s
    rcases h f with hempty | ⟨y, hy⟩
    · exact (hs.isSeparated _ hempty).ext (fun _ _ hb ↦ False.elim hb)
    · obtain ⟨d, hd⟩ := hf
      have hc : c = d := by
        have hr := ConcreteCategory.congr_hom (constantSectionGermMap_restrict Φ M x f y hy) s
        have hu := ConcreteCategory.congr_hom (toSheafify_constantSectionGermMap Φ M y) d
        change constantSectionGermMap Φ M y ((F).obj.map f.op s) = c at hr
        change constantSectionGermMap Φ M y (a.app (op V) d) = d at hu
        exact (hr.symm.trans (congrArg (constantSectionGermMap Φ M y) hd.symm)).trans hu
      have hn := NatTrans.naturality_apply a f.op d
      change a.app (op V) d = (F).obj.map f.op (a.app (op W) d) at hn
      rw [hc, ← hn]
      exact hd

end

section LocalizedEtale

open AlgebraicGeometry

variable {S U : Scheme.{u}} (p : U ⟶ S) [Etale p]
  {R Ω : Type u} [CommRing R] [Field Ω] [IsSepClosed Ω]
  (s : Spec (CommRingCat.of Ω) ⟶ S)

local notation "Φ" => Scheme.pointSmallEtale s
local notation "B" => Scheme.Etale.mk p
local notation "J" => GrothendieckTopology.over (Scheme.smallEtaleTopology S) (B)

instance etaleLocalizationWEqualsLocallyBijective : (J).WEqualsLocallyBijective (ModuleCat.{u} R) := by
  let e := Scheme.etaleLocalization p
  let : e.inverse.IsDenseSubsite J U.smallEtaleTopology := by
    change (Scheme.etaleLocalization p).inverse.IsDenseSubsite J U.smallEtaleTopology
    infer_instance
  let : (e.functor.sheafPushforwardContinuous (ModuleCat.{u} R)
      U.smallEtaleTopology J).EssSurj :=
    (Scheme.etaleLocalizationSheafEquiv p (ModuleCat.{u} R)).essSurj_inverse
  exact GrothendieckTopology.WEqualsLocallyBijective.transport J U.smallEtaleTopology e.functor
    (Functor.IsDenseSubsite.coverPreserving U.smallEtaleTopology J e.functor)

/-- A test scheme over a one-point test scheme is empty or admits a lift
of the chosen geometric point. -/
theorem etaleSlice_emptyCover_or_lift {x : (Φ).fiber.obj (B)} {W V : Over (B)}
    [Subsingleton W.left.left] (w : ((Φ).over x).fiber.obj W) (f : V ⟶ W) :
    (⊥ : Sieve V) ∈ J V ∨ ∃ v : ((Φ).over x).fiber.obj V, ((Φ).over x).fiber.map f v = w := by
  classical
  rcases isEmpty_or_nonempty V.left.left with h | h
  · let := h
    left
    rw [GrothendieckTopology.mem_over_iff, map_bot]
    exact etaleEmptyCover
  · right
    let v₀ := h.some
    obtain ⟨a, ha, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f.left.left w.val.left v₀
      (Subsingleton.elim _ _)
    have hw : f.left.left ≫ W.left.hom = V.left.hom := MorphismProperty.Over.w f.left
    let v : (Φ).fiber.obj V.left := Over.homMk a (by
      change a ≫ V.left.hom = s
      rw [← hw, ← Category.assoc, ha]
      exact Over.w w.val)
    have hv : (Φ).fiber.map f.left v = w.val := Over.OverMorphism.ext ha
    have hm : (Φ).fiber.map V.hom v = x := by
      rw [← Over.w f, Functor.map_comp_apply, hv]
      exact (FunctorToTypes.mem_fromOverSubfunctor_iff (Φ).fiber x w.val).mp w.property
    refine ⟨⟨v, (FunctorToTypes.mem_fromOverSubfunctor_iff (Φ).fiber x v).mpr hm⟩, ?_⟩
    exact Subtype.ext hv

end LocalizedEtale

end HodgeConjecture
