module

public import GaloisObstructionTheory.Hodge.SheafCohomology.PointFiberComparison
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

public section

/-!
# Finite pushforward stalks on a split neighborhood

On a pointed neighborhood on which the pullback of `U` splits, the
restrictions to the individual sheets give a finite product. Passage to
stalks preserves this product and carries each projection to evaluation
at the corresponding lifted point.
-/

set_option autoImplicit false

namespace HodgeConjecture

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u v' u'

noncomputable section

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPullbacks C]
  [LocallySmall.{w} C] {J : GrothendieckTopology C} (Φ : J.Point.{w}) {U W : C}
  (w₀ : Φ.fiber.obj W) {A : Type u'} [Category.{v'} A] [HasColimitsOfSize.{w, w} A]
  (F : Sheaf (J.over U) A)

/-- In a test object over `W`, the sheet given by `s : W ⟶ U` maps into
the product with `U` by the graph of the composite to `U`. -/
@[expose] def localizedSheetInclusion (s : W ⟶ U) :
    Over.map s ⟶ Over.forget W ⋙ Over.star U :=
  Functor.whiskerLeft (Over.map s) (Over.forgetAdjStar U).unit

/-- Restriction of pushforward sections to a sheet on the neighborhood. -/
@[expose] def localizedSheetRestriction (s : W ⟶ U) :
    (Over.forget W).op ⋙ (Over.star U).op ⋙ F.obj ⟶ (Over.map s).op ⋙ F.obj where
  app Z := F.obj.map ((localizedSheetInclusion s).app Z.unop).op
  naturality {Z Z'} a := by
    have h := (localizedSheetInclusion s).naturality a.unop
    simpa only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map,
      Quiver.Hom.unop_op, ← Functor.map_comp, ← op_comp] using
      congrArg (fun f ↦ F.obj.map f.op) h.symm

/-- A pointed test object over `W` induces the pointed test object over a
sheet of `U` by composition with the chart map. -/
def localizedSheetPoint {x : Φ.fiber.obj U} (s : W ⟶ U) (hs : Φ.fiber.map s w₀ = x)
    (Z : Over W) (z : (Φ.over w₀).fiber.obj Z) :
    (Φ.over x).fiber.obj ((Over.map s).obj Z) :=
  ⟨z.val, by
    have hz : Φ.fiber.map Z.hom z.val = w₀ :=
      (FunctorToTypes.mem_fromOverSubfunctor_iff Φ.fiber w₀ _).mp z.property
    rw [FunctorToTypes.mem_fromOverSubfunctor_iff]
    change Φ.fiber.map (Z.hom ≫ s) z.val = x
    rw [Functor.map_comp_apply, hz, hs]⟩

variable [Finite (Φ.fiber.obj U)] [HasFiniteLimits A] [AB5OfSize.{w, w} A]
  (s : Φ.fiber.obj U → (W ⟶ U)) (hs : ∀ x, Φ.fiber.map (s x) w₀ = x)
  (hsplit : IsLimit (Fan.mk ((Over.forget W).op ⋙ (Over.star U).op ⋙ F.obj)
    (fun x ↦ localizedSheetRestriction F (s x))))

include hsplit

/-- The finite product of lifted stalks computes the pushforward stalk
when the sheet restrictions give a product on a pointed neighborhood. -/
def localizedPushforwardStalkProductIso :
    Φ.presheafFiber.obj ((Over.star U).op ⋙ F.obj) ≅
      ∏ᶜ fun x : Φ.fiber.obj U ↦ (Φ.over x).presheafFiber.obj F.obj := by
  let := Fintype.ofFinite (Φ.fiber.obj U)
  let G : ((Over W)ᵒᵖ ⥤ A) ⥤ A := (Φ.over w₀).presheafFiber
  have : PreservesFiniteLimits G := by dsimp [G]; infer_instance
  let components := fun x ↦ (Over.map (s x)).op ⋙ F.obj
  let e := isLimitFanMkObjOfIsLimit G components (fun x ↦ localizedSheetRestriction F (s x)) hsplit
  exact (localizedPresheafFiberIso Φ w₀ ((Over.star U).op ⋙ F.obj)).symm ≪≫
    e.conePointUniqueUpToIso (limit.isLimit _) ≪≫
    Pi.mapIso (fun x ↦ localizedMapPresheafFiberIso Φ w₀ (s x) (hs x) F.obj)

/-- The projection on a germ from the split neighborhood is restriction
to the corresponding sheet, followed by the map to its lifted stalk. -/
@[reassoc]
theorem toPresheafFiber_localizedPushforwardStalkProductIso_hom_π
    (x : Φ.fiber.obj U) (Z : Over W) (z : (Φ.over w₀).fiber.obj Z) :
    Φ.toPresheafFiber Z.left z.val ((Over.star U).op ⋙ F.obj) ≫
        (localizedPushforwardStalkProductIso Φ w₀ F s hs hsplit).hom ≫
        Pi.π (fun y : Φ.fiber.obj U ↦ (Φ.over y).presheafFiber.obj F.obj) x =
      F.obj.map ((localizedSheetInclusion (s x)).app Z).op ≫
        (Φ.over x).toPresheafFiber _ (localizedSheetPoint Φ w₀ (s x) (hs x) Z z) F.obj := by
  have hloc : Φ.toPresheafFiber Z.left z.val ((Over.star U).op ⋙ F.obj) ≫
        (localizedPresheafFiberIso Φ w₀ ((Over.star U).op ⋙ F.obj)).inv =
      (Φ.over w₀).toPresheafFiber Z z ((Over.forget W).op ⋙ (Over.star U).op ⋙ F.obj) := by
    rw [← toPresheafFiber_localizedPresheafFiberIso_hom Φ w₀ _ Z z,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let := Fintype.ofFinite (Φ.fiber.obj U)
  let G : ((Over W)ᵒᵖ ⥤ A) ⥤ A := (Φ.over w₀).presheafFiber
  have : PreservesFiniteLimits G := by dsimp [G]; infer_instance
  let components := fun y ↦ (Over.map (s y)).op ⋙ F.obj
  let hlim := isLimitFanMkObjOfIsLimit G components
    (fun y ↦ localizedSheetRestriction F (s y)) hsplit
  have hπ : (hlim.conePointUniqueUpToIso (limit.isLimit _)).hom ≫
      Pi.π (fun y ↦ G.obj (components y)) x = G.map (localizedSheetRestriction F (s x)) :=
    hlim.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (Discrete.mk x)
  simp only [localizedPushforwardStalkProductIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Pi.mapIso_hom_π, reassoc_of% hloc]
  change (Φ.over w₀).toPresheafFiber Z z _ ≫
      (hlim.conePointUniqueUpToIso (limit.isLimit _)).hom ≫
      Pi.π (fun y ↦ G.obj (components y)) x ≫
      (localizedMapPresheafFiberIso Φ w₀ (s x) (hs x) F.obj).hom = _
  rw [reassoc_of% hπ]
  change (Φ.over w₀).toPresheafFiber Z z _ ≫
      (Φ.over w₀).presheafFiber.map (localizedSheetRestriction F (s x)) ≫ _ = _
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    toPresheafFiber_localizedMapPresheafFiberIso_hom]
  rfl

end

end HodgeConjecture
