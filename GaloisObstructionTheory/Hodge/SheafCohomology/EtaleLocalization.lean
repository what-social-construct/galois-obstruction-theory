module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Over

@[expose] public section

/-!
# Localization of the small étale site

For an étale map `f : U ⟶ S`, the objects étale over `U` identify with
objects in the small étale site of `S` over `f`. Under this equivalence
covering families have the same joint surjectivity condition.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u v w

variable {U S : Scheme.{u}} (f : U ⟶ S) [AlgebraicGeometry.Etale f]

/-- Composition with an étale map, retaining the factorization through it. -/
def etaleToSlice : U.Etale ⥤ Over (Etale.mk f) where
  obj W := Over.mk (MorphismProperty.Over.homMk W.hom : Etale.mk (W.hom ≫ f) ⟶ Etale.mk f)
  map {W V} g := Over.homMk (MorphismProperty.Over.homMk g.left (by
    change g.left ≫ (V.hom ≫ f) = W.hom ≫ f
    rw [← Category.assoc, MorphismProperty.Over.w g]))
    (MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w g))
  map_id _ := Over.OverMorphism.ext (MorphismProperty.Over.Hom.ext rfl)
  map_comp _ _ := Over.OverMorphism.ext (MorphismProperty.Over.Hom.ext rfl)

/-- Regard an étale test scheme equipped with a map to `U` as a test scheme
on `U`. A morphism of objects étale over `S` is itself étale. -/
def etaleFromSlice : Over (Etale.mk f) ⥤ U.Etale where
  obj W := Etale.mk W.hom.left
  map g := MorphismProperty.Over.homMk g.left.left (by
    exact congrArg (fun a ↦ a.left) (Over.w g))
  map_id _ := MorphismProperty.Over.Hom.ext rfl
  map_comp _ _ := MorphismProperty.Over.Hom.ext rfl

/-- The small étale category of `U` is the slice over `U ⟶ S` of the small
étale category of `S`. -/
def etaleLocalization : U.Etale ≌ Over (Etale.mk f) where
  functor := etaleToSlice f
  inverse := etaleFromSlice f
  unitIso := NatIso.ofComponents (fun W ↦ by
    refine MorphismProperty.Over.isoMk (by
      change W.left ≅ W.left
      exact Iso.refl _) ?_
    change 𝟙 W.left ≫ W.hom = W.hom
    exact Category.id_comp _)
    (by
      intro W V g
      apply MorphismProperty.Over.Hom.ext
      change g.left ≫ 𝟙 V.left = 𝟙 W.left ≫ g.left
      simp)
  counitIso := NatIso.ofComponents (fun W ↦ by
    refine Over.isoMk (MorphismProperty.Over.isoMk (by
      change W.left.left ≅ W.left.left
      exact Iso.refl _) ?_) ?_
    · change 𝟙 W.left.left ≫ W.left.hom = W.hom.left ≫ f
      rw [Category.id_comp]
      exact (MorphismProperty.Over.w W.hom).symm
    · apply MorphismProperty.Over.Hom.ext
      change 𝟙 W.left.left ≫ W.hom.left = W.hom.left
      exact Category.id_comp _)
    (by
      intro W V g
      apply Over.OverMorphism.ext
      apply MorphismProperty.Over.Hom.ext
      change g.left.left ≫ 𝟙 V.left.left = 𝟙 W.left.left ≫ g.left.left
      simp)
  functor_unitIso_comp W := by
    apply Over.OverMorphism.ext
    apply MorphismProperty.Over.Hom.ext
    exact Category.id_comp (𝟙 W.left)

instance : (etaleLocalization f).inverse.IsDenseSubsite
    (S.smallEtaleTopology.over (Etale.mk f)) U.smallEtaleTopology where
  functorPushforward_mem_iff {W T} := by
    obtain ⟨ι, Z, g, rfl⟩ := T.exists_eq_ofArrows
    rw [Sieve.functorPushforward_ofArrows, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_ofArrows, ofArrows_mem_smallEtaleTopology_iff,
      ofArrows_mem_smallEtaleTopology_iff]
    change (⋃ i, Set.range (g i).left.left) = Set.univ ↔
      (⋃ i, Set.range (g i).left.left) = Set.univ
    exact Iff.rfl

/-- Sheaves on `U` identify with sheaves on the small étale site of `S`
localized at `U ⟶ S`. -/
def etaleLocalizationSheafEquiv (A : Type w) [Category.{v} A] :
    Sheaf U.smallEtaleTopology A ≌ Sheaf (S.smallEtaleTopology.over (Etale.mk f)) A :=
  (etaleLocalization f).sheafCongr _ _ _

/-- Pushforward along an étale map. A section over a test scheme `W` is a
section over the pullback of `W` along `f`, viewed as a test scheme over `U`. -/
noncomputable def etalePushforward (A : Type w) [Category.{v} A] :
    Sheaf U.smallEtaleTopology A ⥤ Sheaf S.smallEtaleTopology A :=
  (etaleLocalizationSheafEquiv f A).functor ⋙
    (Over.star (Etale.mk f)).sheafPushforwardContinuous A _ _

/-- The geometric fiber of an étale test scheme is the type of lifts of
the geometric point over the base. -/
noncomputable def pointSmallEtaleFiberMkEquiv {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) :
    (pointSmallEtale s).fiber.obj (Etale.mk f) ≃ (Over.mk s ⟶ Over.mk f) := by
  change (Over.mk s ⟶ Over.mk f) ≃ (Over.mk s ⟶ Over.mk f)
  exact Equiv.refl _

end AlgebraicGeometry.Scheme
