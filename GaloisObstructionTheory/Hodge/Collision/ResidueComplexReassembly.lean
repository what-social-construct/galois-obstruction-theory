module

public import GaloisObstructionTheory.Hodge.Collision.ArtinianComplexFibers
public import GaloisObstructionTheory.Hodge.Collision.ResidueFiberReassembly
public import Mathlib.CategoryTheory.Pi.Basic

@[expose] public section

/-!
# Reassembling a family of residue-field cochain complexes

Degreewise products over the coordinate ring reassemble a family of complexes
over the individual residue fields. Over a reduced Artinian ring, taking a
fiber of this product recovers the complex at the chosen point naturally.
-/

set_option autoImplicit false

namespace HodgeConjecture.ResidueComplexReassembly

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

noncomputable section

universe u

variable (A : Type u) [CommRing A]

local notation "Y" => Spec (CommRingCat.of A)

attribute [local instance] affineResidueAlgebra

/-- The category with one residue-field complex per point and pointwise cochain maps. -/
abbrev Family := (x : Y) → CochainComplex (ModuleCat.{u} ((Y).residueField x)) ℤ

/-- Reassemble the complexes by taking the product of their terms and differentials degreewise. -/
def product (F : Family A) : CochainComplex (ModuleCat.{u} A) ℤ where
  X i := ModuleCat.of A ((x : Y) →
    (ModuleCat.restrictScalars (algebraMap A ↥((Y).residueField x))).obj ((F x).X i))
  d i j := ModuleCat.ofHom (LinearMap.piMap fun x : Y ↦
    ((ModuleCat.restrictScalars (algebraMap A ↥((Y).residueField x))).map ((F x).d i j)).hom)
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    funext x
    change (F x).d i j (m x) = 0
    rw [(F x).shape i j hij]
    rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    funext x
    exact congrArg (fun f : (F x).X i ⟶ (F x).X k ↦ f (m x)) ((F x).d_comp_d i j k)

variable {F G : Family A}

/-- Apply each cochain map in the family on its own coordinate. -/
def productMap (f : F ⟶ G) : product A F ⟶ product A G where
  f i := ModuleCat.ofHom (LinearMap.piMap fun x : Y ↦
    ((ModuleCat.restrictScalars (algebraMap A ↥((Y).residueField x))).map ((f x).f i)).hom)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    funext x
    exact congrArg (fun g : (F x).X i ⟶ (G x).X j ↦ g (m x)) ((f x).comm i j)

/-- The degreewise product of the family, with scalars restricted to the coordinate ring. -/
def productFunctor : Family A ⥤ CochainComplex (ModuleCat.{u} A) ℤ where
  obj := product A
  map := productMap A
  map_id _ := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  map_comp _ _ := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl

/-- Taking the residue-field complex at each point is a functor into the category of families. -/
def fibersFunctor : CochainComplex (ModuleCat.{u} A) ℤ ⥤ Family A :=
  Functor.pi' fun x : Y ↦
    (ModuleCat.extendScalars (algebraMap A ↥((Y).residueField x))).mapHomologicalComplex
      (ComplexShape.up ℤ)

variable [IsArtinianRing A] [_root_.IsReduced A]

/-- The residue fiber of the reassembled complex recovers the specified complex at that point. -/
def fiberProductIso (F : Family A) (x : Y) :
    ArtinianComplexFibers.fiber A x (product A F) ≅ F x :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (ResidueFiberReassembly.equiv A (fun y ↦ (F y).X i) x).toModuleIso)
    (fun i j _ ↦ by
      apply ModuleCat.ExtendScalars.hom_ext
      intro m
      change (F x).d i j ((1 : (Y).residueField x) • m x) =
        (1 : (Y).residueField x) • (F x).d i j (m x)
      simp only [one_smul])

/-- On a pure tensor, the recovered term is scalar multiplication in the chosen coordinate. -/
@[simp] theorem fiberProductIso_hom_f_tmul (F : Family A) (x : Y) (i : ℤ)
    (a : (Y).residueField x) (m : (product A F).X i) :
    (fiberProductIso A F x).hom.f i (a ⊗ₜ[A] m) = a • m x :=
  ResidueFiberReassembly.equiv_tmul A (fun y ↦ (F y).X i) x a m

/-- Every coordinatewise cochain map commutes with recovery of the chosen fiber. -/
theorem fiberProductIso_natural (f : F ⟶ G) (x : Y) :
    ArtinianComplexFibers.fiberMap A x (productMap A f) ≫ (fiberProductIso A G x).hom =
      (fiberProductIso A F x).hom ≫ f x := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change (1 : (Y).residueField x) • (f x).f i (m x) =
    (f x).f i ((1 : (Y).residueField x) • m x)
  simp only [one_smul]

/-- Taking all fibers after reassembly is naturally isomorphic to the identity on families. -/
def counitIso : productFunctor A ⋙ fibersFunctor A ≅ 𝟭 (Family A) :=
  NatIso.ofComponents
    (fun F ↦ CategoryTheory.Pi.isoMk fun x ↦ fiberProductIso A F x)
    (fun f ↦ funext fun x ↦ fiberProductIso_natural A f x)

/-- Residue-field scalar extension and degreewise products are inverse equivalences on complexes. -/
def equivalence : CochainComplex (ModuleCat.{u} A) ℤ ≌ Family A where
  functor := fibersFunctor A
  inverse := productFunctor A
  unitIso := ArtinianComplexFibers.naturalIso A
  counitIso := counitIso A
  functor_unitIso_comp E := by
    funext x
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change (1 : (Y).residueField x) • ((ArtinianComplexFibers.iso A E).hom.f i m x) =
      (1 : (Y).residueField x) ⊗ₜ[A] m
    rw [one_smul]
    exact ArtinianComplexFibers.iso_hom_f_apply A E i m x

end

end HodgeConjecture.ResidueComplexReassembly
