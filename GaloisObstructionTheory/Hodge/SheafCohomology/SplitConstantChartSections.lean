module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleConstantSections
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleSplitStalk
public import GaloisObstructionTheory.Hodge.SheafCohomology.PushforwardStalkEvaluation
public import Mathlib.Algebra.Category.ModuleCat.Products
import all GaloisObstructionTheory.Hodge.SheafCohomology.EtaleConstantSections
import all GaloisObstructionTheory.Hodge.SheafCohomology.EtaleLocalization
import all GaloisObstructionTheory.Hodge.SheafCohomology.EtaleSplitFamily
import all GaloisObstructionTheory.Hodge.SheafCohomology.EtaleSplitStalk
import all Mathlib.CategoryTheory.Functor.TypeValuedFlat

public section

/-!
# The germ of a section on a split chart

On a one-point split étale chart, the sections of a constant pushforward
restrict to one constant section on each graph. The germ map is the
product of the germs on these graphs.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section

variable {S X : Scheme.{u}} (p : X ⟶ S) [Etale p] {W : S.Etale}
  {Ω R : Type u} [Field Ω] [IsSepClosed Ω] [CommRing R]
  (q : Spec (CommRingCat.of Ω) ⟶ S)
  (w₀ : (Scheme.pointSmallEtale q).fiber.obj W) (M : ModuleCat.{u} R)

local notation "Φ" => Scheme.pointSmallEtale q
local notation "CoverObj" => Scheme.Etale.mk p
local notation "I" => Functor.obj (GrothendieckTopology.Point.fiber (Φ)) (CoverObj)

variable (s : (Scheme.pointSmallEtale q).fiber.obj (Scheme.Etale.mk p) →
    (W ⟶ Scheme.Etale.mk p))
  (hs : ∀ x, (Scheme.pointSmallEtale q).fiber.map (s x) w₀ = x)

private def splitChartLift (x : I) : ((Φ).over x).fiber.obj (Over.mk (𝟙 W ≫ s x)) :=
  ⟨w₀, (FunctorToTypes.mem_fromOverSubfunctor_iff (Φ).fiber x
    (U := Over.mk (𝟙 W ≫ s x)) w₀).mpr (by
      change (Φ).fiber.map (𝟙 W ≫ s x) w₀ = x
      simpa only [Category.id_comp] using hs x)⟩

private theorem splitChartLift_graph (x : I) :
    ((Φ).over x).fiber.map (localizedGraph (𝟙 W ≫ s x)) (splitChartLift p q w₀ s hs x) =
      pointedProductLift (Φ) x W w₀ := by
  apply pointedProductLift_unique
  let a : W ⟶ (CoverObj) ⨯ W := (localizedGraph (𝟙 W ≫ s x)).left
  have ha : a ≫ prod.snd = 𝟙 W := by
    dsimp only [a]
    rw [localizedGraph_left, prod.lift_snd]
  change (Φ).fiber.map prod.snd ((Φ).fiber.map a w₀) = w₀
  rw [← Functor.map_comp_apply, ha, (Φ).fiber.map_id W]
  rfl

variable [Subsingleton W.left]
  [Finite ((Scheme.pointSmallEtale q).fiber.obj (Scheme.Etale.mk p))]
  [∀ x, IsOpenImmersion (prod.lift (s x) (𝟙 W)).left]
  (hcover : (⋃ x, Set.range (prod.lift (s x) (𝟙 W)).left) = Set.univ)
  (hdisjoint : Pairwise (fun x y ↦ Disjoint (Set.range (prod.lift (s x) (𝟙 W)).left)
    (Set.range (prod.lift (s y) (𝟙 W)).left)))

local notation "F₀" => Functor.obj (constantSheaf (Scheme.smallEtaleTopology X) (ModuleCat R)) M
local notation "P" => Functor.obj (Scheme.etalePushforward p (ModuleCat R)) (F₀)

include hs hcover hdisjoint in
/-- At a pointed one-point split chart, taking the germ of a section of
the actual constant pushforward is an isomorphism. -/
theorem isIso_splitConstantChartGerm : IsIso ((Φ).toPresheafFiber W w₀ (P).obj) := by
  let F := (Scheme.etaleLocalizationSheafEquiv p (ModuleCat.{u} R)).functor.obj (F₀)
  let c := (Scheme.etaleLocalizationConstantSheafIso p R).app M
  let Z (x : I) : Over (CoverObj) := Over.mk (𝟙 W ≫ s x)
  let (x : I) : Subsingleton (Z x).left.left := by
    change Subsingleton W.left
    infer_instance
  let sections (x : I) := F.obj.obj (op (Z x))
  let stalks (x : I) := ((Φ).over x).sheafFiber.obj F
  let coeff (x : I) := Scheme.etaleLocalizationConstantSheafLiftedStalkIso p R (Φ) x M
  let r (x : I) : sections x ≅ stalks x :=
    ((evaluation (Over (CoverObj))ᵒᵖ (ModuleCat.{u} R)).obj (op (Z x))).mapIso
      ((sheafToPresheaf _ _).mapIso c) ≪≫
    constantSectionGermIso ((Φ).over x) M (splitChartLift p q w₀ s hs x)
      (etaleSlice_emptyCover_or_lift p q _) ≪≫ (coeff x).symm
  have hr (x : I) : (r x).hom = ((Φ).over x).toPresheafFiber (Z x)
      (splitChartLift p q w₀ s hs x) F.obj := by
    apply (cancel_mono (coeff x).hom).mp
    change c.hom.hom.app (op (Z x)) ≫
        constantSectionGermMap ((Φ).over x) M (splitChartLift p q w₀ s hs x) ≫
        (coeff x).inv ≫ (coeff x).hom = _
    rw [Iso.inv_hom_id, Category.comp_id]
    change c.hom.hom.app (op (Z x)) ≫ ((Φ).over x).toPresheafFiber (Z x) _ _ ≫
        (constantSheafFiberIso ((Φ).over x) M).hom =
      ((Φ).over x).toPresheafFiber (Z x) _ F.obj ≫ ((Φ).over x).presheafFiber.map c.hom.hom ≫
        (constantSheafFiberIso ((Φ).over x) M).hom
    exact (GrothendieckTopology.Point.toPresheafFiber_naturality_assoc ((Φ).over x)
      c.hom.hom (Z x) (splitChartLift p q w₀ s hs x) (constantSheafFiberIso ((Φ).over x) M).hom).symm
  let hsections := isLimitSheafFanOfEtaleSplitFamily s hcover hdisjoint (𝟙 W) F
  let sectionIso := hsections.conePointUniqueUpToIso (productIsProduct sections)
  let stalkIso := etalePushforwardStalkIsoOfSplit p (Φ) w₀ s hs hcover hdisjoint (F₀)
  have section_π (x : I) : sectionIso.hom ≫ Pi.π sections x =
      F.obj.map (localizedGraph (𝟙 W ≫ s x)).op :=
    IsLimit.conePointUniqueUpToIso_hom_comp hsections (productIsProduct sections) ⟨x⟩
  have stalk_π (x : I) : stalkIso.hom ≫ Pi.π stalks x = localizedPushforwardStalkEvaluation (Φ) x F := by
    dsimp only [stalkIso, etalePushforwardStalkIsoOfSplit]
    apply localizedPushforwardStalkProductIso_hom_π_eq_evaluation
  let germ := (Φ).toPresheafFiber W w₀ (P).obj
  have h : germ ≫ stalkIso.hom = (sectionIso ≪≫ Pi.mapIso r).hom := by
    apply Pi.hom_ext
    intro x
    rw [Category.assoc, stalk_π, Iso.trans_hom, Category.assoc, Pi.mapIso_hom_π,
      ← Category.assoc, section_π, hr]
    change (Φ).toPresheafFiber W w₀ ((Over.star (CoverObj)).op ⋙ F.obj) ≫
        localizedPushforwardStalkEvaluation (Φ) x F = _
    rw [toPresheafFiber_localizedPushforwardStalkEvaluation,
      GrothendieckTopology.Point.toPresheafFiber_w, splitChartLift_graph]
  let : IsIso (germ ≫ stalkIso.hom) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right germ stalkIso.hom

/-- A chart section is recovered uniquely from its germ in the pushforward stalk. -/
def splitConstantChartGermIso : (P).obj.obj (op W) ≅ (Φ).sheafFiber.obj (P) := by
  letI := isIso_splitConstantChartGerm p q w₀ M s hs hcover hdisjoint
  exact asIso ((Φ).toPresheafFiber W w₀ (P).obj)

end

end HodgeConjecture
