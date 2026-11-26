module

public import GaloisObstructionTheory.Hodge.SheafCohomology.SplitPushforwardStalk
public import Mathlib.CategoryTheory.Limits.Types.Products
import all GaloisObstructionTheory.Hodge.SheafCohomology.SplitPushforwardStalk
import all Mathlib.CategoryTheory.Functor.TypeValuedFlat

public section

/-!
# Evaluation of a pushforward stalk at a lift

A germ of the pushforward from the localized site at `U` can be evaluated at
any point of its fiber over the base geometric point. This constructs the
individual components of the finite pushforward stalk comparison.
-/

set_option autoImplicit false

namespace HodgeConjecture

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u v' u'

noncomputable section

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] [LocallySmall.{w} C]
  {J : GrothendieckTopology C} (Φ : J.Point.{w}) {U : C} (x : Φ.fiber.obj U)

private def productFiberIso (Z : C) :
    Φ.fiber.obj (U ⨯ Z) ≅ (Φ.fiber.obj U × Φ.fiber.obj Z) :=
  (PreservesLimitPair.iso Φ.fiber U Z) ≪≫ Types.binaryProductIso _ _

@[simp]
private theorem productFiberIso_hom_fst {Z : C} (p : Φ.fiber.obj (U ⨯ Z)) :
    ((productFiberIso (U := U) Φ Z).hom p).1 = Φ.fiber.map prod.fst p := by
  change (((productFiberIso (U := U) Φ Z).hom ≫ ↾Prod.fst) p) = _
  rw [productFiberIso, Iso.trans_hom, Category.assoc, Types.binaryProductIso_hom_comp_fst,
    PreservesLimitPair.iso_hom, prodComparison_fst]

@[simp]
private theorem productFiberIso_hom_snd {Z : C} (p : Φ.fiber.obj (U ⨯ Z)) :
    ((productFiberIso (U := U) Φ Z).hom p).2 = Φ.fiber.map prod.snd p := by
  change (((productFiberIso (U := U) Φ Z).hom ≫ ↾Prod.snd) p) = _
  rw [productFiberIso, Iso.trans_hom, Category.assoc, Types.binaryProductIso_hom_comp_snd,
    PreservesLimitPair.iso_hom, prodComparison_snd]

omit [LocallySmall.{w} C] in
private theorem localizedProductProjection_fst (Z : C) (p : Φ.fiber.obj (U ⨯ Z)) :
    Φ.fiber.map ((Over.star U).obj Z).hom p = Φ.fiber.map (prod.fst : U ⨯ Z ⟶ U) p := by
  let π : U ⨯ Z ⟶ U := ((Over.star U).obj Z).hom
  have h : π = (prod.fst : U ⨯ Z ⟶ U) := Over.star_obj_hom U Z
  exact congrArg (fun f : U ⨯ Z ⟶ U ↦ Φ.fiber.map f p) h

/-- The lift of `(x,z)` to the product `U × Z`, viewed on the localized site. -/
def pointedProductLift (Z : C) (z : Φ.fiber.obj Z) :
    (Φ.over x).fiber.obj ((Over.star U).obj Z) :=
  ⟨(productFiberIso Φ Z).inv (x, z), by
    rw [FunctorToTypes.mem_fromOverSubfunctor_iff]
    have h : Φ.fiber.map (prod.fst : U ⨯ Z ⟶ U) ((productFiberIso Φ Z).inv (x, z)) = x := by
      rw [← productFiberIso_hom_fst, Iso.inv_hom_id_apply]
    exact (localizedProductProjection_fst Φ Z _).trans h⟩

@[simp]
theorem pointedProductLift_snd (Z : C) (z : Φ.fiber.obj Z) :
    Φ.fiber.map (prod.snd : U ⨯ Z ⟶ Z) (pointedProductLift Φ x Z z).val = z := by
  change Φ.fiber.map prod.snd ((productFiberIso Φ Z).inv (x, z)) = z
  rw [← productFiberIso_hom_snd, Iso.inv_hom_id_apply]

private theorem localizedProductPoint_fst (Z : C)
    (p : (Φ.over x).fiber.obj ((Over.star U).obj Z)) :
    Φ.fiber.map (prod.fst : U ⨯ Z ⟶ U) p.val = x := by
  have h := (FunctorToTypes.mem_fromOverSubfunctor_iff Φ.fiber x p.val).mp p.property
  exact (localizedProductProjection_fst Φ Z p.val).symm.trans h

/-- A point in the localized product is determined by its second projection. -/
theorem pointedProductLift_unique (Z : C) (z : Φ.fiber.obj Z)
    (p : (Φ.over x).fiber.obj ((Over.star U).obj Z))
    (hp : Φ.fiber.map (prod.snd : U ⨯ Z ⟶ Z) p.val = z) :
    p = pointedProductLift Φ x Z z := by
  apply Subtype.ext
  apply (productFiberIso Φ Z).toEquiv.injective
  change (productFiberIso Φ Z).hom p.val =
    (productFiberIso Φ Z).hom (pointedProductLift Φ x Z z).val
  apply Prod.ext
  · rw [productFiberIso_hom_fst, productFiberIso_hom_fst,
      localizedProductPoint_fst Φ x Z p, localizedProductPoint_fst Φ x Z]
  · rw [productFiberIso_hom_snd, productFiberIso_hom_snd, hp, pointedProductLift_snd]

@[simp]
theorem pointedProductLift_map {Z Z' : C} (a : Z ⟶ Z') (z : Φ.fiber.obj Z) :
    (Φ.over x).fiber.map ((Over.star U).map a) (pointedProductLift Φ x Z z) =
      pointedProductLift Φ x Z' (Φ.fiber.map a z) := by
  apply pointedProductLift_unique
  let p : Φ.fiber.obj (U ⨯ Z) := (pointedProductLift Φ x Z z).val
  change Φ.fiber.map prod.snd
      (Φ.fiber.map (prod.map (𝟙 U) a) p) = _
  rw [← Functor.map_comp_apply, prod.map_snd, Functor.map_comp_apply]
  exact congrArg (fun v => Φ.fiber.map a v) (pointedProductLift_snd Φ x Z z)

@[simp]
theorem pointOverHom_pointedProductLift {Ψ : J.Point.{w}} (g : Ψ ⟶ Φ)
    (Z : C) (z : Φ.fiber.obj Z) :
    (pointOverHom Φ g x).hom.app ((Over.star U).obj Z) (pointedProductLift Φ x Z z) =
      pointedProductLift Ψ (g.hom.app U x) Z (g.hom.app Z z) := by
  apply pointedProductLift_unique
  rw [pointOverHom_app_val]
  change Ψ.fiber.map prod.snd (g.hom.app (U ⨯ Z) (pointedProductLift Φ x Z z).val) = _
  rw [← NatTrans.naturality_apply, pointedProductLift_snd]

variable {A : Type u'} [Category.{v'} A] [HasColimitsOfSize.{w, w} A]
  (F : Sheaf (J.over U) A)

/-- The canonical map from a pushforward stalk to an individual lifted stalk. -/
def localizedPushforwardStalkEvaluation :
    Φ.sheafFiber.obj (((Over.star U).sheafPushforwardContinuous A J (J.over U)).obj F) ⟶
      (Φ.over x).sheafFiber.obj F :=
  Φ.presheafFiberDesc (P := (Over.star U).op ⋙ F.obj)
    (fun Z z ↦ (Φ.over x).toPresheafFiber _ (pointedProductLift Φ x Z z) F.obj) (by
      intro Z Z' a z
      simp)

@[reassoc (attr := simp)]
theorem toPresheafFiber_localizedPushforwardStalkEvaluation (Z : C) (z : Φ.fiber.obj Z) :
    Φ.toPresheafFiber Z z ((Over.star U).op ⋙ F.obj) ≫
        localizedPushforwardStalkEvaluation Φ x F =
      (Φ.over x).toPresheafFiber _ (pointedProductLift Φ x Z z) F.obj :=
  Φ.toPresheafFiber_presheafFiberDesc _ _ _ _

/-- Evaluation at a lift is natural under a change of base point. -/
@[reassoc]
theorem localizedPushforwardStalkEvaluation_point_naturality {Ψ : J.Point.{w}}
    (g : Ψ ⟶ Φ) :
    g.sheafFiber.app (((Over.star U).sheafPushforwardContinuous A J (J.over U)).obj F) ≫
        localizedPushforwardStalkEvaluation Ψ (g.hom.app U x) F =
      localizedPushforwardStalkEvaluation Φ x F ≫ (pointOverHom Φ g x).sheafFiber.app F := by
  let P := (Over.star U).op ⋙ F.obj
  let g' := pointOverHom Φ g x
  change g.presheafFiber.app P ≫ localizedPushforwardStalkEvaluation Ψ (g.hom.app U x) F =
    localizedPushforwardStalkEvaluation Φ x F ≫ g'.presheafFiber.app F.obj
  apply Φ.presheafFiber_hom_ext
  intro Z z
  have hbase : Φ.toPresheafFiber Z z P ≫ g.presheafFiber.app P =
      Ψ.toPresheafFiber Z (g.hom.app Z z) P := by
    rw [GrothendieckTopology.Point.Hom.presheafFiber_app]
    exact Φ.toPresheafFiber_presheafFiberDesc _ _ Z z
  have hlift : (Φ.over x).toPresheafFiber _ (pointedProductLift Φ x Z z) F.obj ≫
        g'.presheafFiber.app F.obj =
      (Ψ.over (g.hom.app U x)).toPresheafFiber _
        (g'.hom.app _ (pointedProductLift Φ x Z z)) F.obj := by
    rw [GrothendieckTopology.Point.Hom.presheafFiber_app]
    exact (Φ.over x).toPresheafFiber_presheafFiberDesc _ _ _ _
  rw [← Category.assoc, hbase, toPresheafFiber_localizedPushforwardStalkEvaluation,
    toPresheafFiber_localizedPushforwardStalkEvaluation_assoc, hlift]
  change _ = (Ψ.over (g.hom.app U x)).toPresheafFiber _
    ((pointOverHom Φ g x).hom.app _ (pointedProductLift Φ x Z z)) F.obj
  rw [pointOverHom_pointedProductLift]

variable [HasPullbacks C] {W : C} (w₀ : Φ.fiber.obj W)
  [Finite (Φ.fiber.obj U)] [HasFiniteLimits A] [AB5OfSize.{w, w} A]
  (s : Φ.fiber.obj U → (W ⟶ U)) (hs : ∀ y, Φ.fiber.map (s y) w₀ = y)
  (hsplit : IsLimit (Fan.mk ((Over.forget W).op ⋙ (Over.star U).op ⋙ F.obj)
    (fun y ↦ localizedSheetRestriction F (s y))))

omit [HasPullbacks C] [Finite (Φ.fiber.obj U)] in
private theorem localizedSheetInclusion_map_point
    (Z : Over W) (z : (Φ.over w₀).fiber.obj Z) :
    (Φ.over x).fiber.map ((localizedSheetInclusion (s x)).app Z)
        (localizedSheetPoint Φ w₀ (s x) (hs x) Z z) =
      pointedProductLift Φ x Z.left z.val := by
  apply pointedProductLift_unique
  let t : Φ.fiber.obj Z.left := z.val
  let a : Z.left ⟶ U ⨯ Z.left :=
    ((Over.forgetAdjStar U).unit.app ((Over.map (s x)).obj Z)).left
  have ha : a ≫ prod.snd = 𝟙 Z.left := by
    dsimp only [a]
    rw [Over.forgetAdjStar_unit_app_left, prod.lift_snd]
    rfl
  change Φ.fiber.map prod.snd (Φ.fiber.map a t) = t
  rw [← Functor.map_comp_apply, ha, Φ.fiber.map_id Z.left]
  rfl

/-- The projection of the split stalk comparison is evaluation at the
corresponding lift on every germ. -/
@[reassoc]
theorem localizedPushforwardStalkProductIso_hom_π_eq_evaluation :
    (localizedPushforwardStalkProductIso Φ w₀ F s hs hsplit).hom ≫
        Pi.π (fun y : Φ.fiber.obj U ↦ (Φ.over y).presheafFiber.obj F.obj) x =
      localizedPushforwardStalkEvaluation Φ x F := by
  apply (cancel_epi (localizedPresheafFiberIso Φ w₀ ((Over.star U).op ⋙ F.obj)).hom).mp
  apply (Φ.over w₀).presheafFiber_hom_ext
  intro Z z
  simp only [toPresheafFiber_localizedPresheafFiberIso_hom_assoc,
    toPresheafFiber_localizedPushforwardStalkProductIso_hom_π,
    toPresheafFiber_localizedPushforwardStalkEvaluation]
  rw [GrothendieckTopology.Point.toPresheafFiber_w, localizedSheetInclusion_map_point]
  rfl

end

end HodgeConjecture
