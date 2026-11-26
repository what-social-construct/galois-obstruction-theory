module

public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionEtaleChart
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleSkyscraper
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.FieldTheory.Galois.GaloisClosure

@[expose] public section

/-!
# Coordinates of a skyscraper sheaf at a geometric field point

Sections on an étale chart are functions on its geometric lifts. On a
finite Galois chart the lifts are indexed by the finite Galois group.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CollisionIdeals Opposite

universe u

noncomputable section

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]

local notation "S" => Spec (CommRingCat.of K)
local notation "Φ" => Scheme.pointSmallEtale (affineCollisionMap K Ω)

section Sections

variable (R : Type u) [CommRing R]

local instance : HasProducts.{u} (ModuleCat.{u} R) := fun I ↦
  (ModuleCat.hasLimits (R := R)).has_limits_of_shape (Discrete I)

/-- The skyscraper sheaf at the geometric point of the small étale site. -/
abbrev fieldEtaleSkyscraperSheaf (M : ModuleCat.{u} R) :=
  (Φ).skyscraperSheaf M

local notation "Sky" => fieldEtaleSkyscraperSheaf K Ω R

/-- The sections of the skyscraper sheaf are functions on the lifts of
the geometric point. -/
def fieldEtaleSkyscraperSectionsEquiv (M : ModuleCat.{u} R) (W : (S).Etale) :
    (Sky M).obj.obj (op W) ≃ₗ[R] ((Φ).fiber.obj W → M) :=
  (ModuleCat.piIsoPi (fun _ : (Φ).fiber.obj W ↦ M)).toLinearEquiv

theorem fieldEtaleSkyscraperSectionsEquiv_apply (M : ModuleCat.{u} R) (W : (S).Etale)
    (s : (Sky M).obj.obj (op W)) (w : (Φ).fiber.obj W) :
    fieldEtaleSkyscraperSectionsEquiv K Ω R M W s w = Pi.π (fun _ ↦ M) w s :=
  ModuleCat.piIsoPi_hom_ker_subtype_apply (fun _ : (Φ).fiber.obj W ↦ M) w s

/-- Restriction of a skyscraper section precomposes the function on lifts. -/
theorem fieldEtaleSkyscraperSectionsEquiv_restrict (M : ModuleCat.{u} R)
    {W W' : (S).Etale} (g : W' ⟶ W) (s : (Sky M).obj.obj (op W))
    (w : (Φ).fiber.obj W') :
    fieldEtaleSkyscraperSectionsEquiv K Ω R M W' ((Sky M).obj.map g.op s) w =
      fieldEtaleSkyscraperSectionsEquiv K Ω R M W s ((Φ).fiber.map g w) := by
  rw [fieldEtaleSkyscraperSectionsEquiv_apply, fieldEtaleSkyscraperSectionsEquiv_apply]
  let F : (Φ).fiber.obj W → ModuleCat.{u} R := fun _ ↦ M
  let F' : (Φ).fiber.obj W' → ModuleCat.{u} R := fun _ ↦ M
  have h : (Sky M).obj.map g.op ≫ Pi.π F' w = Pi.π F ((Φ).fiber.map g w) := by
    change Pi.map' (f := F) (g := F') ((Φ).fiber.map g) (fun _ ↦ 𝟙 M) ≫ Pi.π F' w =
      Pi.π F ((Φ).fiber.map g w)
    rw [Pi.map'_comp_π, Category.comp_id]
  exact ConcreteCategory.congr_hom h s

/-- The counit sends a skyscraper germ to the value at the geometric lift
used to represent it. -/
theorem fieldEtaleSkyscraperCounit_germ (M : ModuleCat.{u} R) (W : (S).Etale)
    (s : (Sky M).obj.obj (op W)) (w : (Φ).fiber.obj W) :
    (fieldEtaleSkyscraperAdjunction K Ω R).counit.app M
        ((Φ).toPresheafFiber W w (Sky M).obj s) =
      fieldEtaleSkyscraperSectionsEquiv K Ω R M W s w := by
  let adj := fieldEtaleSkyscraperAdjunction K Ω R
  let P := (Sky M).obj
  have hε : adj.counit.app M = ((Φ).skyscraperPresheafHomEquiv (P := P) (M := M)).symm (𝟙 P) := by
    rw [← adj.homEquiv_symm_id]
    exact (Φ).skyscraperSheafAdjunction_homEquiv_symm_apply (𝟙 (Sky M))
  have h := (Φ).toPresheafFiber_skyscraperPresheafHomEquiv_symm (P := P) (M := M) (𝟙 P) W w
  rw [← hε, NatTrans.id_app, Category.id_comp] at h
  rw [fieldEtaleSkyscraperSectionsEquiv_apply]
  exact ConcreteCategory.congr_hom h s

end Sections

/-- The geometric lifts to a finite Galois chart are its embeddings in
the geometric field, indexed by the chart's Galois group. -/
def finiteGaloisChartPointEquiv (N : FiniteGaloisIntermediateField K Ω) :
    (N ≃ₐ[K] N) ≃ (Φ).fiber.obj (splittingFieldEtaleObject K N) := by
  change (N ≃ₐ[K] N) ≃ AffineAlgebraPoint K N Ω
  exact (Normal.algHomEquivAut K Ω N).symm.trans (affineAlgebraPointEquiv K N Ω)

/-- The absolute automorphism acts on the marked lift through its restriction
to the finite Galois chart. -/
theorem finiteGaloisChartPointEquiv_absolute (N : FiniteGaloisIntermediateField K Ω)
    (σ : Ω ≃ₐ[K] Ω) :
    finiteGaloisChartPointEquiv K Ω N (AlgEquiv.restrictNormalHom N σ) =
      (affineEtalePointHom K Ω σ).hom.app (splittingFieldEtaleObject K N)
        (collisionSplitChartPoint K N Ω) := by
  rw [affineEtalePointHom_app]
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K N Ω).comp
      (AlgEquiv.restrictNormalHom N σ).toAlgHom).toRingHom) =
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap N Ω))
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact σ.restrictNormal_commutes N

end

end HodgeConjecture
