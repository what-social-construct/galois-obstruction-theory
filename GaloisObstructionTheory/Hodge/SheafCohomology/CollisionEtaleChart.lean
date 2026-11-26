module

public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionGeometricPoints
public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionSplitCover
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleLocalization
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.RingTheory.Etale.Field

@[expose] public section

/-!
# The split affine collision in the small étale site

The spectrum of the normal closure is a pointed étale neighborhood for the
geometric fiber of the collision spectrum. Each pair of embeddings gives
its chart map into the collision spectrum.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open Algebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits CollisionIdeals

noncomputable section

universe u

/-- A finite separable extension is an étale algebra over its base. -/
theorem algebraEtale_of_finiteSeparable (K L : Type u) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] : Algebra.Etale K L where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable K L
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- The spectrum map associated with an étale algebra is étale. -/
theorem affineCollisionMap_etale (K A : Type u) [CommRing K] [CommRing A]
    [Algebra K A] [Algebra.Etale K A] : Etale (affineCollisionMap K A) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)

variable (K L N Ω : Type u) [Field K] [Field L] [Field N] [Field Ω]
  [Algebra K L] [Algebra K N] [Algebra K Ω]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [FiniteDimensional K N] [Algebra.IsSeparable K N]

/-- The collision spectrum as a small étale object over the base field. -/
def collisionEtaleObject : (Spec (.of K)).Etale :=
  letI : Algebra.Etale K L := algebraEtale_of_finiteSeparable K L
  letI : Algebra.Etale K (CollisionAlgebra K L) := Algebra.Etale.comp K L (CollisionAlgebra K L)
  letI := affineCollisionMap_etale K (CollisionAlgebra K L)
  Scheme.Etale.mk (affineCollisionMap K (CollisionAlgebra K L))

/-- The spectrum of the splitting field as a small étale object. -/
def splittingFieldEtaleObject : (Spec (.of K)).Etale :=
  letI : Algebra.Etale K N := algebraEtale_of_finiteSeparable K N
  letI := affineCollisionMap_etale K N
  Scheme.Etale.mk (affineCollisionMap K N)

local notation "U" => collisionEtaleObject K L
local notation "W" => splittingFieldEtaleObject K N
local notation "Pairs" => (L →ₐ[K] N) × (L →ₐ[K] N)

/-- The chart arrow associated with a pair of embeddings. -/
def collisionSheetChartMap (ij : Pairs) : W ⟶ U :=
  let p := collisionGeometricPointEquiv K L N ij
  MorphismProperty.Over.homMk p.left (Over.w p)

@[simp]
theorem collisionSheetChartMap_left (ij : Pairs) :
    (collisionSheetChartMap K L N ij).left =
      Spec.map (CommRingCat.ofHom (collisionPairEvaluation ij.1 ij.2).toRingHom) :=
  rfl

variable [IsSepClosed Ω] [Algebra N Ω] [IsScalarTower K N Ω] [IsNormalClosure K L N]

local notation "Φ" => Scheme.pointSmallEtale (affineCollisionMap K Ω)

/-- The lift of the geometric base point to the splitting field. -/
def collisionSplitChartPoint : (Φ).fiber.obj W := by
  change AffineAlgebraPoint K N Ω
  exact affineAlgebraPointEquiv K N Ω (IsScalarTower.toAlgHom K N Ω)

/-- The geometric fiber of the collision spectrum is indexed by the
pairs of embeddings into the marked normal closure. -/
def normalClosureCollisionEtalePointEquiv : Pairs ≃ (Φ).fiber.obj U := by
  change Pairs ≃ AffineAlgebraPoint K (CollisionAlgebra K L) Ω
  exact normalClosureCollisionPointEquiv K L N Ω

instance collisionEtalePointFiber_finite : Finite ((Φ).fiber.obj U) := by
  change Finite (AffineAlgebraPoint K (CollisionAlgebra K L) Ω)
  exact Finite.of_equiv ((L →ₐ[K] Ω) × (L →ₐ[K] Ω)) (collisionGeometricPointEquiv K L Ω)

/-- The chart arrow sends the chosen lift to its geometric collision point. -/
theorem collisionSheetChartMap_point (ij : Pairs) :
    (Φ).fiber.map (collisionSheetChartMap K L N ij) (collisionSplitChartPoint K N Ω) =
      normalClosureCollisionEtalePointEquiv K L N Ω ij := by
  change affineAlgebraPointEquiv K N Ω (IsScalarTower.toAlgHom K N Ω) ≫
    collisionGeometricPointEquiv K L N ij = normalClosureCollisionPointEquiv K L N Ω ij
  rw [normalClosureCollisionPointEquiv_apply, collisionGeometricPointEquiv_postcomp]

/-- The chart indexed by the actual points of the geometric fiber. -/
def collisionEtaleSplitChart (x : (Φ).fiber.obj U) : W ⟶ U :=
  collisionSheetChartMap K L N ((normalClosureCollisionEtalePointEquiv K L N Ω).symm x)

@[simp]
theorem collisionEtaleSplitChart_point (x : (Φ).fiber.obj U) :
    (Φ).fiber.map (collisionEtaleSplitChart K L N Ω x) (collisionSplitChartPoint K N Ω) = x := by
  rw [collisionEtaleSplitChart, collisionSheetChartMap_point, Equiv.apply_symm_apply]

/-- The product in the small étale site has the underlying split collision
scheme with the splitting-field projection first. -/
def collisionEtaleChartProductIso :
    (U ⨯ W).left ≅ pullback (affineCollisionMap K N)
      (affineCollisionMap K (CollisionAlgebra K L)) := by
  have h : IsPullback (prod.fst : U ⨯ W ⟶ U).left (prod.snd : U ⨯ W ⟶ W).left
      (affineCollisionMap K (CollisionAlgebra K L)) (affineCollisionMap K N) :=
    IsPullback.of_isLimit (IsLimit.pullbackConeEquivBinaryFanInverse
      (isLimitOfHasBinaryProductOfPreservesLimit (Scheme.Etale.forget (Spec (.of K))) _ _))
  exact h.isoPullback ≪≫ pullbackSymmetry _ _

local notation "splits" => IsNormalClosure.splits (F := K) (K := L) (L := N)
local notation "e" => collisionEtaleChartProductIso K L N
local notation "θ" => normalClosureCollisionEtalePointEquiv K L N Ω

private theorem collisionChartGraph_comp_split (x : (Φ).fiber.obj U) :
    (prod.lift (collisionEtaleSplitChart K L N Ω x) (𝟙 W)).left ≫ (e).hom =
      splitCollisionSection K L N splits ((θ).symm x) := by
  let s := collisionEtaleSplitChart K L N Ω x
  let g := prod.lift s (𝟙 W)
  have hfst : g.left ≫ (prod.fst : U ⨯ W ⟶ U).left = s.left :=
    congrArg (fun a : W ⟶ U => a.left) (by simp [g] : g ≫ prod.fst = s)
  have hsnd : g.left ≫ (prod.snd : U ⨯ W ⟶ W).left = 𝟙 (W).left :=
    congrArg (fun a : W ⟶ W => a.left) (by simp [g] : g ≫ prod.snd = 𝟙 W)
  change g.left ≫ (e).hom = _
  apply pullback.hom_ext
  · simpa [collisionEtaleChartProductIso, Category.assoc] using! hsnd
  · simpa [collisionEtaleChartProductIso, Category.assoc, s, collisionEtaleSplitChart] using hfst

/-- Each graph is an open immersion into the product on the small étale site. -/
theorem collisionEtaleSplitChartGraph_isOpenImmersion (x : (Φ).fiber.obj U) :
    IsOpenImmersion (prod.lift (collisionEtaleSplitChart K L N Ω x) (𝟙 W)).left := by
  have : IsOpenImmersion
      ((prod.lift (collisionEtaleSplitChart K L N Ω x) (𝟙 W)).left ≫ (e).hom) := by
    rw [collisionChartGraph_comp_split]
    infer_instance
  exact IsOpenImmersion.of_comp _ (e).hom

private theorem collisionChartGraph_range (x : (Φ).fiber.obj U) :
    Set.range (prod.lift (collisionEtaleSplitChart K L N Ω x) (𝟙 W)).left =
      (e).hom ⁻¹' Set.range (splitCollisionSection K L N splits ((θ).symm x)) := by
  rw [← collisionChartGraph_comp_split, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have injective : Function.Injective (fun p : (U ⨯ W).left ↦ (e).hom p) :=
    (e).hom.homeomorph.injective
  exact (Set.preimage_image_eq _ injective).symm

/-- The graph ranges cover the product in the small étale site. -/
theorem collisionEtaleSplitChartGraph_cover :
    (⋃ x, Set.range (prod.lift (collisionEtaleSplitChart K L N Ω x) (𝟙 W)).left) = Set.univ := by
  simp only [collisionChartGraph_range, ← Set.preimage_iUnion]
  rw [(θ).symm.surjective.iUnion_comp
    (fun ij : Pairs ↦ Set.range (splitCollisionSection K L N splits ij)),
    splitCollisionSection_cover, Set.preimage_univ]

/-- Distinct geometric fiber points give graphs with disjoint ranges. -/
theorem collisionEtaleSplitChartGraph_disjoint :
    Pairwise (fun x y ↦ Disjoint
      (Set.range (prod.lift (collisionEtaleSplitChart K L N Ω x) (𝟙 W)).left)
      (Set.range (prod.lift (collisionEtaleSplitChart K L N Ω y) (𝟙 W)).left)) := by
  intro x y hxy
  rw [collisionChartGraph_range, collisionChartGraph_range]
  exact (splitCollisionSection_disjoint K L N splits
    (fun h ↦ hxy ((θ).symm.injective h))).preimage _

end

end HodgeConjecture
