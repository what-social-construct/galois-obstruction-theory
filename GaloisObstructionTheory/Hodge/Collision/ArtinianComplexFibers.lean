module

public import GaloisObstructionTheory.Hodge.Collision.ModuleFiberNaturality
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive

@[expose] public section

/-!
# Cochain complexes over a reduced Artinian ring

Extension of scalars gives a complex over the residue field at each affine point.
Their degreewise product, viewed over the original ring, recovers the original
cochain complex naturally when the ring is Artinian and reduced.
-/

set_option autoImplicit false

namespace HodgeConjecture.ArtinianComplexFibers

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

noncomputable section

universe u

variable (A : Type u) [CommRing A]

local notation "X" => Spec (CommRingCat.of A)

attribute [local instance] affineResidueAlgebra

/-- The product of the residue-field scalar extensions, with scalars restricted to `A`. -/
def moduleFiberProduct : ModuleCat.{u} A ⥤ ModuleCat.{u} A where
  obj M := ModuleCat.of A ((x : X) → ((X).residueField x) ⊗[A] M)
  map f := ModuleCat.ofHom (LinearMap.piMap fun x : X ↦ f.hom.lTensor ↥((X).residueField x))
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext x
    exact LinearMap.lTensor_id_apply ↥((X).residueField x) M (z x)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext x
    exact LinearMap.lTensor_comp_apply ↥((X).residueField x) g.hom f.hom (z x)

instance : (moduleFiberProduct A).PreservesZeroMorphisms where
  map_zero M N := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext x
    change (0 : M →ₗ[A] N).lTensor _ (z x) = 0
    rw [LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- Scalar extension of a cochain complex to the scheme residue field at `x`. -/
def fiber (x : X) (E : CochainComplex (ModuleCat.{u} A) ℤ) :
    CochainComplex (ModuleCat.{u} ((X).residueField x)) ℤ :=
  ((ModuleCat.extendScalars (algebraMap A ↥((X).residueField x))).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj E

/-- The product complex has a tensor product at each point and a coordinatewise differential. -/
def fiberProduct (E : CochainComplex (ModuleCat.{u} A) ℤ) :
    CochainComplex (ModuleCat.{u} A) ℤ :=
  ((moduleFiberProduct A).mapHomologicalComplex (ComplexShape.up ℤ)).obj E

variable {E F : CochainComplex (ModuleCat.{u} A) ℤ}

/-- The component of a cochain map on each tensor product gives a map of fiber products. -/
def fiberProductMap (f : E ⟶ F) : fiberProduct A E ⟶ fiberProduct A F :=
  ((moduleFiberProduct A).mapHomologicalComplex (ComplexShape.up ℤ)).map f

/-- Scalar extension of a cochain map to a single residue field. -/
def fiberMap (x : X) (f : E ⟶ F) : fiber A x E ⟶ fiber A x F :=
  ((ModuleCat.extendScalars (algebraMap A ↥((X).residueField x))).mapHomologicalComplex
    (ComplexShape.up ℤ)).map f

/-- The coordinate of the product differential is the residue-field differential. -/
theorem fiberProduct_d_apply (E : CochainComplex (ModuleCat.{u} A) ℤ) (i j : ℤ)
    (z : (fiberProduct A E).X i) (x : X) :
    (fiberProduct A E).d i j z x = (fiber A x E).d i j (z x) := rfl

/-- The coordinate of a product cochain map is the map on the corresponding fiber. -/
theorem fiberProductMap_f_apply (f : E ⟶ F) (i : ℤ) (z : (fiberProduct A E).X i) (x : X) :
    (fiberProductMap A f).f i z x = (fiberMap A x f).f i (z x) := rfl

/-- The fiber differential applies the original differential to the module factor. -/
@[simp] theorem fiber_d_tmul (E : CochainComplex (ModuleCat.{u} A) ℤ) (x : X)
    (i j : ℤ) (a : (X).residueField x) (m : E.X i) :
    (fiber A x E).d i j (a ⊗ₜ[A] m) = a ⊗ₜ[A] (E.d i j m) := rfl

variable [IsArtinianRing A] [_root_.IsReduced A]

/-- The canonical degreewise residue-field decomposition commutes with each differential. -/
def iso (E : CochainComplex (ModuleCat.{u} A) ℤ) : E ≅ fiberProduct A E :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (artinianModuleFiberEquiv A (E.X i)).toModuleIso)
    (fun i j _ ↦ ModuleCat.hom_ext (artinianModuleFiberEquiv_natural A (E.d i j).hom).symm)

@[simp] theorem iso_hom_f_apply (E : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ)
    (m : E.X i) (x : X) :
    (iso A E).hom.f i m x = (1 : (X).residueField x) ⊗ₜ[A] m :=
  artinianModuleFiberEquiv_apply A (E.X i) m x

/-- Every cochain map commutes with the canonical decomposition. -/
theorem iso_natural (f : E ⟶ F) :
    f ≫ (iso A F).hom = (iso A E).hom ≫ fiberProductMap A f := by
  apply HomologicalComplex.hom_ext
  intro i
  exact ModuleCat.hom_ext (artinianModuleFiberEquiv_natural A (f.f i).hom)

/-- The decomposition is a natural isomorphism on the category of cochain complexes. -/
def naturalIso :
    𝟭 (CochainComplex (ModuleCat.{u} A) ℤ) ≅
      (moduleFiberProduct A).mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.ofComponents (iso A) (fun f ↦ iso_natural A f)

end

end HodgeConjecture.ArtinianComplexFibers
