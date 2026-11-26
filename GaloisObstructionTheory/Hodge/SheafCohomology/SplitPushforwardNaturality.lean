module

public import GaloisObstructionTheory.Hodge.SheafCohomology.SplitPushforwardStalk

public section

/-!
# Naturality of the split-neighborhood stalk product

Under the split-neighborhood comparison, a morphism on the pushforward
stalk acts by the product of its morphisms on the lifted stalks.
-/

set_option autoImplicit false

namespace HodgeConjecture

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u v' u'

noncomputable section

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPullbacks C]
  [LocallySmall.{w} C] {J : GrothendieckTopology C} (Φ : J.Point.{w}) {U W : C}
  (w₀ : Φ.fiber.obj W) {A : Type u'} [Category.{v'} A] [HasColimitsOfSize.{w, w} A]
  [Finite (Φ.fiber.obj U)] [HasFiniteLimits A] [AB5OfSize.{w, w} A]
  {F F' : Sheaf (J.over U) A} (s : Φ.fiber.obj U → (W ⟶ U))
  (hs : ∀ x, Φ.fiber.map (s x) w₀ = x)
  (hsplit : IsLimit (Fan.mk ((Over.forget W).op ⋙ (Over.star U).op ⋙ F.obj)
    (fun x ↦ localizedSheetRestriction F (s x))))
  (hsplit' : IsLimit (Fan.mk ((Over.forget W).op ⋙ (Over.star U).op ⋙ F'.obj)
    (fun x ↦ localizedSheetRestriction F' (s x))))

/-- A morphism of sheaves on the localized site acts in the split stalk
coordinates by its individual maps on the lifted stalks. -/
@[reassoc]
theorem localizedPushforwardStalkProductIso_naturality (a : F ⟶ F') :
    Φ.presheafFiber.map (Functor.whiskerLeft (Over.star U).op a.hom) ≫
        (localizedPushforwardStalkProductIso Φ w₀ F' s hs hsplit').hom =
      (localizedPushforwardStalkProductIso Φ w₀ F s hs hsplit).hom ≫
        Limits.Pi.map (fun x : Φ.fiber.obj U ↦ (Φ.over x).presheafFiber.map a.hom) := by
  apply Limits.Pi.hom_ext
  intro x
  simp only [Category.assoc, Pi.map_π]
  apply (cancel_epi (localizedPresheafFiberIso Φ w₀ ((Over.star U).op ⋙ F.obj)).hom).mp
  apply (Φ.over w₀).presheafFiber_hom_ext
  intro Z z
  simp only [toPresheafFiber_localizedPresheafFiberIso_hom_assoc,
    GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    GrothendieckTopology.Point.toPresheafFiber_naturality, Functor.whiskerLeft_app,
    toPresheafFiber_localizedPushforwardStalkProductIso_hom_π,
    toPresheafFiber_localizedPushforwardStalkProductIso_hom_π_assoc]
  exact (a.hom.naturality_assoc ((localizedSheetInclusion (s x)).app Z).op _).symm

end

end HodgeConjecture
