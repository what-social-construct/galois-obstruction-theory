module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Sites.Point.Over
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import all Mathlib.CategoryTheory.Functor.TypeValuedFlat

public section

/-!
# Stalks on pointed localizations

Étale neighborhoods equipped with a map to a chosen pointed neighborhood
compute the same stalk. The stalk of a constant sheaf is its coefficient
object. Both comparisons keep track of the maps from sections to germs.
-/

set_option autoImplicit false

namespace HodgeConjecture

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u v' u'

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) {A : Type u'} [Category.{v'} A] [HasColimitsOfSize.{w, w} A]

noncomputable section

section Localization

variable [LocallySmall.{w} C] {W : C} (w₀ : Φ.fiber.obj W)

private abbrev pointedNeighborhoodForget : (Φ.over w₀).fiber.Elements ⥤ Φ.fiber.Elements :=
  (FunctorToTypes.fromOverFunctorElementsEquivalence Φ.fiber w₀).functor ⋙ Over.forget _

private instance : (pointedNeighborhoodForget Φ w₀).Initial := by
  let e := FunctorToTypes.fromOverFunctorElementsEquivalence Φ.fiber w₀
  let := e.isEquivalence_functor
  exact Functor.initial_equivalence_comp e.functor (Over.forget _)

/-- The stalk may be computed after localization at a pointed neighborhood. -/
def localizedPresheafFiberIso (P : Cᵒᵖ ⥤ A) :
    (Φ.over w₀).presheafFiber.obj ((Over.forget W).op ⋙ P) ≅ Φ.presheafFiber.obj P :=
  Functor.Final.colimitIso (pointedNeighborhoodForget Φ w₀).op
    ((Functor.Elements.π Φ.fiber).op ⋙ P)

@[reassoc (attr := simp)]
theorem toPresheafFiber_localizedPresheafFiberIso_hom (P : Cᵒᵖ ⥤ A)
    (Z : Over W) (z : (Φ.over w₀).fiber.obj Z) :
    (Φ.over w₀).toPresheafFiber Z z ((Over.forget W).op ⋙ P) ≫
        (localizedPresheafFiberIso Φ w₀ P).hom = Φ.toPresheafFiber Z.left z.val P :=
  Functor.Final.ι_colimitIso_hom (pointedNeighborhoodForget Φ w₀).op
    ((Functor.Elements.π Φ.fiber).op ⋙ P) (op ((Φ.over w₀).fiber.elementsMk Z z))

variable [HasPullbacks C] {U : C} {x : Φ.fiber.obj U}

private def pointedNeighborhoodMap (f : W ⟶ U) (hf : Φ.fiber.map f w₀ = x) :
    (Φ.over w₀).fiber.Elements ⥤ (Φ.over x).fiber.Elements :=
  (FunctorToTypes.fromOverFunctorElementsEquivalence Φ.fiber w₀).functor ⋙
    Over.map (Functor.Elements.homMk f hf) ⋙
    (FunctorToTypes.fromOverFunctorElementsEquivalence Φ.fiber x).inverse

private instance (f : W ⟶ U) (hf : Φ.fiber.map f w₀ = x) :
    (pointedNeighborhoodMap Φ w₀ f hf).Initial := by
  let a : Φ.fiber.elementsMk W w₀ ⟶ Φ.fiber.elementsMk U x := Functor.Elements.homMk f hf
  let e₁ := FunctorToTypes.fromOverFunctorElementsEquivalence Φ.fiber w₀
  let e₂ := FunctorToTypes.fromOverFunctorElementsEquivalence Φ.fiber x
  let := Functor.initial_of_adjunction (Over.mapPullbackAdj a)
  let := e₁.isEquivalence_functor
  let := e₂.isEquivalence_inverse
  let := Functor.initial_comp_equivalence (Over.map a) e₂.inverse
  exact Functor.initial_equivalence_comp e₁.functor _

/-- A map of pointed neighborhoods preserves the stalk computed in the slice. -/
def localizedMapPresheafFiberIso (f : W ⟶ U) (hf : Φ.fiber.map f w₀ = x)
    (P : (Over U)ᵒᵖ ⥤ A) :
    (Φ.over w₀).presheafFiber.obj ((Over.map f).op ⋙ P) ≅ (Φ.over x).presheafFiber.obj P :=
  Functor.Final.colimitIso (pointedNeighborhoodMap Φ w₀ f hf).op
    ((Functor.Elements.π (Φ.over x).fiber).op ⋙ P)

@[reassoc (attr := simp)]
theorem toPresheafFiber_localizedMapPresheafFiberIso_hom (f : W ⟶ U)
    (hf : Φ.fiber.map f w₀ = x) (P : (Over U)ᵒᵖ ⥤ A)
    (Z : Over W) (z : (Φ.over w₀).fiber.obj Z) :
    (Φ.over w₀).toPresheafFiber Z z ((Over.map f).op ⋙ P) ≫
        (localizedMapPresheafFiberIso Φ w₀ f hf P).hom =
      (Φ.over x).toPresheafFiber ((Over.map f).obj Z)
        ⟨z.val, by
          have hz : Φ.fiber.map Z.hom z.val = w₀ :=
            (FunctorToTypes.mem_fromOverSubfunctor_iff Φ.fiber w₀ _).mp z.property
          rw [FunctorToTypes.mem_fromOverSubfunctor_iff]
          change Φ.fiber.map (Z.hom ≫ f) z.val = x
          rw [Functor.map_comp_apply, hz, hf]⟩ P :=
  Functor.Final.ι_colimitIso_hom (pointedNeighborhoodMap Φ w₀ f hf).op
    ((Functor.Elements.π (Φ.over x).fiber).op ⋙ P) (op ((Φ.over w₀).fiber.elementsMk Z z))

end Localization

variable [LocallySmall.{w} C] in
/-- A morphism of points also identifies their lifts over a common test object. -/
def pointOverHom {Ψ : J.Point.{w}} (g : Ψ ⟶ Φ) {U : C} (x : Φ.fiber.obj U) :
    Ψ.over (g.hom.app U x) ⟶ Φ.over x where
  hom := {
    app Z := ↾fun z ↦ ⟨g.hom.app Z.left z.val, by
      rw [FunctorToTypes.mem_fromOverSubfunctor_iff]
      have hz := (FunctorToTypes.mem_fromOverSubfunctor_iff Φ.fiber x z.val).mp z.property
      rw [← NatTrans.naturality_apply, hz]⟩
    naturality Z Z' a := by
      ext z
      apply Subtype.ext
      exact NatTrans.naturality_apply g.hom a.left z.val }

variable [LocallySmall.{w} C] in
@[simp]
theorem pointOverHom_app_val {Ψ : J.Point.{w}} (g : Ψ ⟶ Φ) {U : C} (x : Φ.fiber.obj U)
    (Z : Over U) (z : (Φ.over x).fiber.obj Z) :
    ((pointOverHom Φ g x).hom.app Z z).val = g.hom.app Z.left z.val := by
  unfold pointOverHom
  rfl

/-- The coefficients of a constant presheaf identify with its stalk. -/
def constantPresheafFiberIso (M : A) :
    Φ.presheafFiber.obj ((Functor.const Cᵒᵖ).obj M) ≅ M :=
  colimit.isoColimitCocone ⟨_, isColimitConstCocone Φ.fiber.Elementsᵒᵖ M⟩

@[reassoc (attr := simp)]
theorem toPresheafFiber_constantPresheafFiberIso_hom (M : A)
    (X : C) (x : Φ.fiber.obj X) :
    Φ.toPresheafFiber X x ((Functor.const Cᵒᵖ).obj M) ≫
        (constantPresheafFiberIso Φ M).hom = 𝟙 M :=
  colimit.isoColimitCocone_ι_hom _ _

/-- The coefficients of a constant sheaf identify with its stalk. -/
def constantSheafFiberIso [HasProducts.{w} A] [HasWeakSheafify J A] (M : A) :
    Φ.sheafFiber.obj ((constantSheaf J A).obj M) ≅ M :=
  (Φ.presheafToSheafCompSheafFiberIso A).app ((Functor.const Cᵒᵖ).obj M) ≪≫
    constantPresheafFiberIso Φ M

/-- Changing the point on a constant presheaf fixes its coefficients. -/
theorem constantPresheafFiberIso_point_naturality {Ψ : J.Point.{w}} (g : Ψ ⟶ Φ) (M : A) :
    g.presheafFiber.app ((Functor.const Cᵒᵖ).obj M) ≫ (constantPresheafFiberIso Ψ M).hom =
      (constantPresheafFiberIso Φ M).hom := by
  apply Φ.presheafFiber_hom_ext
  intro X x
  let P := (Functor.const Cᵒᵖ).obj M
  have h : Φ.toPresheafFiber X x P ≫ g.presheafFiber.app P =
      Ψ.toPresheafFiber X (g.hom.app X x) P := by
    rw [GrothendieckTopology.Point.Hom.presheafFiber_app]
    exact Φ.toPresheafFiber_presheafFiberDesc _ _ X x
  rw [← Category.assoc, h, toPresheafFiber_constantPresheafFiberIso_hom,
    toPresheafFiber_constantPresheafFiberIso_hom]

/-- Changing the point on a constant sheaf fixes its coefficients. -/
theorem constantSheafFiberIso_point_naturality [HasProducts.{w} A] [HasWeakSheafify J A]
    {Ψ : J.Point.{w}} (g : Ψ ⟶ Φ) (M : A) :
    g.sheafFiber.app ((constantSheaf J A).obj M) ≫ (constantSheafFiberIso Ψ M).hom =
      (constantSheafFiberIso Φ M).hom := by
  let P := (Functor.const Cᵒᵖ).obj M
  let e (Θ : J.Point.{w}) := (Θ.presheafToSheafCompSheafFiberIso A).app P
  apply (cancel_epi (e Φ).inv).mp
  change (e Φ).inv ≫ g.presheafFiber.app ((presheafToSheaf J A).obj P).obj ≫
      (e Ψ).hom ≫ (constantPresheafFiberIso Ψ M).hom =
    (e Φ).inv ≫ (e Φ).hom ≫ (constantPresheafFiberIso Φ M).hom
  have h := g.presheafFiber.naturality (toSheafify J P)
  change (e Φ).inv ≫ g.presheafFiber.app ((presheafToSheaf J A).obj P).obj =
    g.presheafFiber.app P ≫ (e Ψ).inv at h
  rw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  exact constantPresheafFiberIso_point_naturality Φ g M

end

end HodgeConjecture
