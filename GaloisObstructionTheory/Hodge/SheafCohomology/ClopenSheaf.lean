module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

@[expose] public section

/-!
# Sheaf splitting from sectionwise disjoint covers

Restriction to the localized site at `U` followed by pushforward has
sections over `W` given by `F(U × W)`. For a clopen inclusion this is the
extension by zero of the restriction. Sectionwise product comparisons give
the global biproduct isomorphism and its diagonal projector.
-/

set_option autoImplicit false

namespace HodgeConjecture

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v u' v'

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]
  {D : Type u'} [Category.{v'} D] {J : GrothendieckTopology C}
  (F : Sheaf J D)

/-- Pushforward of the restriction of `F` to the site localized at `U`. -/
def pushforwardLocalizedRestriction (U : C) : Sheaf J D :=
  ((Over.star U).sheafPushforwardContinuous D J (J.over U)).obj (F.over U)

/-- Restriction on sections along the projection `U × W ⟶ W`. -/
def toPushforwardLocalizedRestriction (U : C) : F ⟶ pushforwardLocalizedRestriction F U where
  hom.app W := F.obj.map (prod.snd : U ⨯ unop W ⟶ unop W).op
  hom.naturality := by
    intro W W' g
    simp [pushforwardLocalizedRestriction, ← Functor.map_comp, ← op_comp]
    rfl

variable (U V : C)
  (sectionsProduct : ∀ W : C, IsLimit (BinaryFan.mk
    (F.obj.map (prod.snd : U ⨯ W ⟶ W).op)
    (F.obj.map (prod.snd : V ⨯ W ⟶ W).op)))

include sectionsProduct

/-- The restriction maps give a product cone when they give a product on
sections over every site object. -/
def sheafRestrictionProductIsLimit : IsLimit (BinaryFan.mk
    (toPushforwardLocalizedRestriction F U) (toPushforwardLocalizedRestriction F V)) := by
  apply isLimitOfReflects (sheafToPresheaf J D)
  apply evaluationJointlyReflectsLimits
  intro W
  let eval := sheafToPresheaf J D ⋙ (evaluation Cᵒᵖ D).obj W
  change IsLimit (eval.mapCone (BinaryFan.mk
    (toPushforwardLocalizedRestriction F U) (toPushforwardLocalizedRestriction F V)))
  exact (isLimitMapConeBinaryFanEquiv eval _ _).symm (sectionsProduct (unop W))

variable [HasZeroMorphisms (Sheaf J D)]

section Biproduct

variable [HasBinaryBiproducts (Sheaf J D)]

/-- The comparison to the biproduct is induced by the two restrictions. -/
def sheafRestrictionSumIso :
    F ≅ pushforwardLocalizedRestriction F U ⊞ pushforwardLocalizedRestriction F V :=
  (sheafRestrictionProductIsLimit F U V sectionsProduct).conePointUniqueUpToIso
    (BinaryBiproduct.isLimit _ _)

@[reassoc (attr := simp)]
theorem sheafRestrictionSumIso_hom_fst :
    (sheafRestrictionSumIso F U V sectionsProduct).hom ≫ biprod.fst =
      toPushforwardLocalizedRestriction F U :=
  (sheafRestrictionProductIsLimit F U V sectionsProduct).conePointUniqueUpToIso_hom_comp
    (BinaryBiproduct.isLimit _ _) (Discrete.mk WalkingPair.left)

@[reassoc (attr := simp)]
theorem sheafRestrictionSumIso_hom_snd :
    (sheafRestrictionSumIso F U V sectionsProduct).hom ≫ biprod.snd =
      toPushforwardLocalizedRestriction F V :=
  (sheafRestrictionProductIsLimit F U V sectionsProduct).conePointUniqueUpToIso_hom_comp
    (BinaryBiproduct.isLimit _ _) (Discrete.mk WalkingPair.right)

end Biproduct

/-- The projector that keeps the restriction to `U` and kills the
restriction to `V`. -/
def sheafRestrictionProjector : F ⟶ F :=
  (sheafRestrictionProductIsLimit F U V sectionsProduct).lift
    (BinaryFan.mk (toPushforwardLocalizedRestriction F U) 0)

@[reassoc (attr := simp)]
theorem sheafRestrictionProjector_fst :
    sheafRestrictionProjector F U V sectionsProduct ≫ toPushforwardLocalizedRestriction F U =
      toPushforwardLocalizedRestriction F U :=
  (sheafRestrictionProductIsLimit F U V sectionsProduct).fac _ ⟨WalkingPair.left⟩

@[reassoc (attr := simp)]
theorem sheafRestrictionProjector_snd :
    sheafRestrictionProjector F U V sectionsProduct ≫ toPushforwardLocalizedRestriction F V = 0 :=
  (sheafRestrictionProductIsLimit F U V sectionsProduct).fac _ ⟨WalkingPair.right⟩

theorem sheafRestrictionProjector_idempotent :
    sheafRestrictionProjector F U V sectionsProduct ≫
        sheafRestrictionProjector F U V sectionsProduct =
      sheafRestrictionProjector F U V sectionsProduct := by
  apply BinaryFan.IsLimit.hom_ext (sheafRestrictionProductIsLimit F U V sectionsProduct)
  · simp
  · simp

variable [HasBinaryBiproducts (Sheaf J D)]

/-- The restriction comparison transports the projector to identity on
the first summand and zero on the second. -/
theorem sheafRestrictionProjector_square :
    sheafRestrictionProjector F U V sectionsProduct ≫
        (sheafRestrictionSumIso F U V sectionsProduct).hom =
      (sheafRestrictionSumIso F U V sectionsProduct).hom ≫ biprod.map (𝟙 _) 0 := by
  apply biprod.hom_ext <;> simp

end

end HodgeConjecture
