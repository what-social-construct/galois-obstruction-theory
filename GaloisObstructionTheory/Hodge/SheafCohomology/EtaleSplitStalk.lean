module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleLocalization
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleSplitFamily
public import GaloisObstructionTheory.Hodge.SheafCohomology.SplitPushforwardStalk
public import GaloisObstructionTheory.Hodge.SheafCohomology.SplitPushforwardNaturality
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import all GaloisObstructionTheory.Hodge.SheafCohomology.EtaleSplitFamily

public section

/-!
# Stalk comparison for an étale pushforward on a split chart

Open graph sections on a pointed étale neighborhood give the product of
the lifted stalks. The pushforward is the functor on the actual small
étale site, using the localization equivalence for the source.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v w

noncomputable section

variable {S X : Scheme.{u}} (p : X ⟶ S) [Etale p] {W : S.Etale}
  (Φ : S.smallEtaleTopology.Point.{u}) (w₀ : Φ.fiber.obj W)
  {A : Type w} [Category.{v} A] [HasColimitsOfSize.{u, u} A]
  [HasFiniteLimits A] [AB5OfSize.{u, u} A]
  [Finite (Φ.fiber.obj (Scheme.Etale.mk p))]
  (s : Φ.fiber.obj (Scheme.Etale.mk p) → (W ⟶ Scheme.Etale.mk p))
  (hs : ∀ x, Φ.fiber.map (s x) w₀ = x)
  [∀ x, IsOpenImmersion (prod.lift (s x) (𝟙 W)).left]
  (hcover : (⋃ x, Set.range (prod.lift (s x) (𝟙 W)).left) = Set.univ)
  (hdisjoint : Pairwise (fun x y => Disjoint (Set.range (prod.lift (s x) (𝟙 W)).left)
    (Set.range (prod.lift (s y) (𝟙 W)).left)))

/-- The product of the restrictions after passing to the neighborhood,
before taking stalks. -/
def etaleSplitSheetSectionsProduct (F : Sheaf (S.smallEtaleTopology.over (Scheme.Etale.mk p)) A) :
    IsLimit (Fan.mk ((Over.forget W).op ⋙ (Over.star (Scheme.Etale.mk p)).op ⋙ F.obj)
      (fun x ↦ localizedSheetRestriction F (s x))) := by
  apply evaluationJointlyReflectsLimits
  intro Z
  let G := (evaluation (Over W)ᵒᵖ A).obj Z
  refine (isLimitMapConeFanMkEquiv G (fun x ↦ (Over.map (s x)).op ⋙ F.obj)
    (fun x ↦ localizedSheetRestriction F (s x))).symm ?_
  change IsLimit (Fan.mk (F.obj.obj (op ((Over.star (Scheme.Etale.mk p)).obj Z.unop.left)))
    (fun x ↦ F.obj.map (localizedGraph (Z.unop.hom ≫ s x)).op))
  exact isLimitSheafFanOfEtaleSplitFamily s hcover hdisjoint Z.unop.hom F

/-- On a split étale chart, the stalk of the direct image is the product
over the lifts of the base point, with the source interpreted on its
small étale site. -/
def etalePushforwardStalkIsoOfSplit (F : Sheaf X.smallEtaleTopology A) :
    Φ.sheafFiber.obj ((Scheme.etalePushforward p A).obj F) ≅
      ∏ᶜ fun x : Φ.fiber.obj (Scheme.Etale.mk p) ↦
        (Φ.over x).sheafFiber.obj ((Scheme.etaleLocalizationSheafEquiv p A).functor.obj F) :=
  localizedPushforwardStalkProductIso Φ w₀ _ s hs
    (etaleSplitSheetSectionsProduct p Φ s hcover hdisjoint
      ((Scheme.etaleLocalizationSheafEquiv p A).functor.obj F))

/-- A morphism of sheaves acts componentwise on the lifted stalks. -/
theorem etalePushforwardStalkIsoOfSplit_naturality {F F' : Sheaf X.smallEtaleTopology A}
    (a : F ⟶ F') :
    Φ.sheafFiber.map ((Scheme.etalePushforward p A).map a) ≫
        (etalePushforwardStalkIsoOfSplit p Φ w₀ s hs hcover hdisjoint F').hom =
      (etalePushforwardStalkIsoOfSplit p Φ w₀ s hs hcover hdisjoint F).hom ≫
        Limits.Pi.map (fun x : Φ.fiber.obj (Scheme.Etale.mk p) ↦
          (Φ.over x).sheafFiber.map ((Scheme.etaleLocalizationSheafEquiv p A).functor.map a)) :=
  localizedPushforwardStalkProductIso_naturality Φ w₀ s hs
    (etaleSplitSheetSectionsProduct p Φ s hcover hdisjoint
      ((Scheme.etaleLocalizationSheafEquiv p A).functor.obj F))
    (etaleSplitSheetSectionsProduct p Φ s hcover hdisjoint
      ((Scheme.etaleLocalizationSheafEquiv p A).functor.obj F'))
    ((Scheme.etaleLocalizationSheafEquiv p A).functor.map a)

end

end HodgeConjecture
