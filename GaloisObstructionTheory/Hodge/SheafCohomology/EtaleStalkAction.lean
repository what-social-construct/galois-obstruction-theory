module

public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionGeometricPoints
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Point.Category

@[expose] public section

/-!
# The automorphism action on an étale stalk over a field

A base-preserving automorphism of the geometric point acts on every étale
test point by precomposition on spectra. The induced endomorphism of the
stalk is natural in the sheaf and acts on germs through that same change of
test point.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v w

noncomputable section

variable (K Ω : Type u) [CommRing K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]

local notation "S" => Spec (CommRingCat.of K)
local notation "φ" => affineCollisionMap K Ω
local notation "P" => Scheme.pointSmallEtale (affineCollisionMap K Ω)

/-- A field automorphism induces a morphism of the corresponding small
étale point. Its map on tests is precomposition by the spectrum morphism. -/
def affineEtalePointHom (σ : Ω ≃ₐ[K] Ω) : P ⟶ P where
  hom := Functor.whiskerLeft (Scheme.Etale.forget S)
    (coyoneda.map (affineAlgebraPointEquiv K Ω Ω σ.toAlgHom).op)

@[simp]
theorem affineEtalePointHom_app (σ : Ω ≃ₐ[K] Ω) (W : (S).Etale) (x : (P).fiber.obj W) :
    (affineEtalePointHom K Ω σ).hom.app W x =
      affineAlgebraPointEquiv K Ω Ω σ.toAlgHom ≫
        (show Over.mk φ ⟶ (Scheme.Etale.forget S).obj W from x) :=
  rfl

@[simp]
theorem affineEtalePointHom_one : affineEtalePointHom K Ω 1 = 𝟙 P := by
  apply GrothendieckTopology.Point.hom_ext
  ext W x
  change affineAlgebraPointEquiv K Ω Ω (1 : Ω ≃ₐ[K] Ω).toAlgHom ≫ x = x
  apply Over.OverMorphism.ext
  change Spec.map (𝟙 (CommRingCat.of Ω)) ≫ x.left = x.left
  rw [Spec.map_id, Category.id_comp]

theorem affineEtalePointHom_mul (σ τ : Ω ≃ₐ[K] Ω) :
    affineEtalePointHom K Ω (σ * τ) = affineEtalePointHom K Ω σ ≫ affineEtalePointHom K Ω τ := by
  apply GrothendieckTopology.Point.hom_ext
  ext W x
  change affineAlgebraPointEquiv K Ω Ω (σ * τ).toAlgHom ≫ x =
      affineAlgebraPointEquiv K Ω Ω σ.toAlgHom ≫ (affineAlgebraPointEquiv K Ω Ω τ.toAlgHom ≫ x)
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (σ * τ).toRingHom) ≫ x.left =
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ x.left
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

variable (A : Type w) [Category.{v} A] [HasColimitsOfSize.{u, u} A]

/-- Automorphisms act on the stalk functor by natural endomorphisms. -/
def affineEtaleStalkAction : (Ω ≃ₐ[K] Ω) →* End ((P).sheafFiber (A := A)) where
  toFun σ := End.of (affineEtalePointHom K Ω σ).sheafFiber
  map_one' := by
    apply End.ext
    change (affineEtalePointHom K Ω 1).sheafFiber = 𝟙 _
    rw [affineEtalePointHom_one, GrothendieckTopology.Point.Hom.sheafFiber_id]
  map_mul' σ τ := by
    apply End.ext
    change (affineEtalePointHom K Ω (σ * τ)).sheafFiber =
      (affineEtalePointHom K Ω τ).sheafFiber ≫ (affineEtalePointHom K Ω σ).sheafFiber
    rw [affineEtalePointHom_mul, GrothendieckTopology.Point.Hom.sheafFiber_comp]

@[reassoc (attr := simp)]
theorem affineEtaleStalkAction_germ (σ : Ω ≃ₐ[K] Ω) (F : Sheaf (S).smallEtaleTopology A)
    (W : (S).Etale) (x : (P).fiber.obj W) :
    (P).toPresheafFiber W x F.obj ≫ (affineEtaleStalkAction K Ω A σ).asHom.app F =
      (P).toPresheafFiber W ((affineEtalePointHom K Ω σ).hom.app W x) F.obj := by
  change (P).toPresheafFiber W x F.obj ≫ (affineEtalePointHom K Ω σ).presheafFiber.app F.obj = _
  rw [GrothendieckTopology.Point.Hom.presheafFiber_app]
  exact (P).toPresheafFiber_presheafFiberDesc _ _ W x

end

end HodgeConjecture
