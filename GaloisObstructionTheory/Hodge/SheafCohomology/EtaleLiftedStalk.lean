module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleLocalization
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Sites.Point.Over
import all Mathlib.CategoryTheory.Functor.TypeValuedFlat

public section

/-!
# Geometric stalks on a localized small étale site

A lift of a geometric point along an étale map determines the same
pointed neighborhoods in the small étale site of the source and in the
localized site of the target. Taking their colimits identifies the stalks.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w

variable {U S : Scheme.{u}} (f : U ⟶ S) [AlgebraicGeometry.Etale f]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
  (x : (pointSmallEtale s).fiber.obj (Etale.mk f))

private abbrev geometricLift : Spec (.of Ω) ⟶ U :=
  ((pointSmallEtaleFiberMkEquiv f s) x).left

private abbrev slicePoint := (pointSmallEtale s).over x

private abbrev sourcePoint := pointSmallEtale (geometricLift f s x)

private theorem geometricLift_comp : geometricLift f s x ≫ f = s :=
  Over.w ((pointSmallEtaleFiberMkEquiv f s) x)

private def liftedPointFiberEquiv (W : Over (Etale.mk f)) :
    (slicePoint f s x).fiber.obj W ≃
      (sourcePoint f s x).fiber.obj ((etaleLocalization f).inverse.obj W) := by
  change (slicePoint f s x).fiber.obj W ≃
    (Over.mk (geometricLift f s x) ⟶ Over.mk W.hom.left)
  refine
    { toFun := fun t ↦ Over.homMk t.val.left ?_
      invFun := fun t ↦ ⟨Over.homMk t.left ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := (FunctorToTypes.mem_fromOverSubfunctor_iff
      (pointSmallEtale s).fiber x t.val).mp t.property
    exact congrArg (fun g : (pointSmallEtale s).fiber.obj (Etale.mk f) ↦ g.left) h
  · change t.left ≫ W.left.hom = s
    have hW : W.hom.left ≫ f = W.left.hom := MorphismProperty.Over.w W.hom
    have ht : t.left ≫ W.hom.left = geometricLift f s x := Over.w t
    rw [← hW, ← Category.assoc, ht, geometricLift_comp]
  · rw [FunctorToTypes.mem_fromOverSubfunctor_iff]
    apply Over.OverMorphism.ext
    change t.left ≫ W.hom.left = geometricLift f s x
    exact Over.w t
  · intro t
    apply Subtype.ext
    apply Over.OverMorphism.ext
    rfl
  · intro t
    apply Over.OverMorphism.ext
    rfl

private def liftedPointFiberIso :
    (slicePoint f s x).fiber ≅ (etaleLocalization f).inverse ⋙ (sourcePoint f s x).fiber :=
  NatIso.ofComponents (fun W ↦ (liftedPointFiberEquiv f s x W).toIso)
    (by
      intro W W' g
      apply ConcreteCategory.hom_ext
      intro t
      apply Over.OverMorphism.ext
      rfl)

private def liftedNeighborhoods :
    (slicePoint f s x).fiber.Elements ⥤ (sourcePoint f s x).fiber.Elements :=
  (liftedPointFiberIso f s x).hom.mapElements ⋙
    Functor.Elements.precomp (etaleLocalization f).inverse (sourcePoint f s x).fiber

private instance : (liftedNeighborhoods f s x).Faithful where
  map_injective h := by
    apply Functor.Elements.hom_ext
    apply (etaleLocalization f).inverse.map_injective
    exact congrArg Functor.Elements.Hom.hom h

private instance : (liftedNeighborhoods f s x).Full where
  map_surjective {W V} a := by
    let E := (etaleLocalization f).inverse
    let g := E.preimage a.hom
    have hg : (slicePoint f s x).fiber.map g W.val = V.val := by
      apply (liftedPointFiberEquiv f s x V.obj).injective
      have h := (((liftedPointFiberIso f s x).hom).naturality_apply g W.val).symm
      change liftedPointFiberEquiv f s x V.obj ((slicePoint f s x).fiber.map g W.val) =
        (sourcePoint f s x).fiber.map (E.map g) (liftedPointFiberEquiv f s x W.obj W.val) at h
      rw [h, Functor.map_preimage]
      exact a.map_val
    refine ⟨Functor.Elements.homMk g hg, ?_⟩
    apply Functor.Elements.hom_ext
    change E.map g = a.hom
    exact E.map_preimage a.hom

private instance : (liftedNeighborhoods f s x).EssSurj where
  mem_essImage Y := by
    let E := etaleLocalization f
    let W := E.functor.obj Y.obj
    let e : Y.obj ≅ E.inverse.obj W := E.unitIso.app Y.obj
    let y := (sourcePoint f s x).fiber.map e.hom Y.val
    let z := (liftedPointFiberEquiv f s x W).symm y
    refine ⟨Functor.elementsMk _ W z, ⟨Functor.Elements.isoMk e.symm ?_⟩⟩
    change (sourcePoint f s x).fiber.map e.inv (liftedPointFiberEquiv f s x W z) = Y.val
    rw [show liftedPointFiberEquiv f s x W z = y from Equiv.apply_symm_apply _ _]
    simp [y, ← Functor.map_comp_apply]

private instance : (liftedNeighborhoods f s x).IsEquivalence :=
  ⟨inferInstance, inferInstance, inferInstance⟩

variable {A : Type w} [Category.{v} A] [HasColimitsOfSize.{u, u} A]

/-- The stalk at a lifted point in the slice site identifies with the
stalk at that geometric point of the source scheme. -/
def etaleLocalizationLiftedStalkIso (F : Sheaf U.smallEtaleTopology A) :
    ((pointSmallEtale s).over x).sheafFiber.obj
      ((etaleLocalizationSheafEquiv f A).functor.obj F) ≅
    (pointSmallEtale ((pointSmallEtaleFiberMkEquiv f s) x).left).sheafFiber.obj F :=
  Functor.Final.colimitIso (liftedNeighborhoods f s x).op
    ((Functor.Elements.π (sourcePoint f s x).fiber).op ⋙ F.obj)

@[reassoc]
private theorem toPresheafFiber_etaleLocalizationLiftedStalkIso_hom
    (F : Sheaf U.smallEtaleTopology A) (W : Over (Etale.mk f))
    (t : (slicePoint f s x).fiber.obj W) :
    (slicePoint f s x).toPresheafFiber W t
        ((etaleLocalizationSheafEquiv f A).functor.obj F).obj ≫
      (etaleLocalizationLiftedStalkIso f s x F).hom =
    (sourcePoint f s x).toPresheafFiber ((etaleLocalization f).inverse.obj W)
      (liftedPointFiberEquiv f s x W t) F.obj :=
  Functor.Final.ι_colimitIso_hom (liftedNeighborhoods f s x).op
    ((Functor.Elements.π (sourcePoint f s x).fiber).op ⋙ F.obj)
    (op ((slicePoint f s x).fiber.elementsMk W t))

/-- The geometric identification of a lifted stalk intertwines
maps induced by sheaf morphisms. -/
@[reassoc]
theorem etaleLocalizationLiftedStalkIso_naturality {F F' : Sheaf U.smallEtaleTopology A}
    (g : F ⟶ F') :
    ((pointSmallEtale s).over x).sheafFiber.map
        ((etaleLocalizationSheafEquiv f A).functor.map g) ≫
      (etaleLocalizationLiftedStalkIso f s x F').hom =
    (etaleLocalizationLiftedStalkIso f s x F).hom ≫
      (pointSmallEtale ((pointSmallEtaleFiberMkEquiv f s) x).left).sheafFiber.map g := by
  apply (slicePoint f s x).presheafFiber_hom_ext
  intro W t
  let G := (etaleLocalizationSheafEquiv f A).functor
  change (slicePoint f s x).toPresheafFiber W t (G.obj F).obj ≫
      (slicePoint f s x).presheafFiber.map (G.map g).hom ≫
        (etaleLocalizationLiftedStalkIso f s x F').hom =
    (slicePoint f s x).toPresheafFiber W t (G.obj F).obj ≫
      (etaleLocalizationLiftedStalkIso f s x F).hom ≫
        (sourcePoint f s x).presheafFiber.map g.hom
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    toPresheafFiber_etaleLocalizationLiftedStalkIso_hom,
    toPresheafFiber_etaleLocalizationLiftedStalkIso_hom_assoc,
    GrothendieckTopology.Point.toPresheafFiber_naturality]
  rfl

end

end AlgebraicGeometry.Scheme
