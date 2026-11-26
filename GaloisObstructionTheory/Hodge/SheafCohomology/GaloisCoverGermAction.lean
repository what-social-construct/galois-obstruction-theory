module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleStalkAction
public import GaloisObstructionTheory.Hodge.SheafCohomology.GaloisCoverGraphs

public section

/-!
# Galois descent and germs on the splitting field chart

Restriction of sections along a chart automorphism corresponds to the
automorphism of the stalk at a geometric point extending that chart.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w

noncomputable section

variable (K N Ω : Type u) [Field K] [Field N] [Field Ω]
  [Algebra K N] [Algebra K Ω] [Algebra N Ω] [IsScalarTower K N Ω]
  [FiniteDimensional K N] [IsGalois K N] [IsSepClosed Ω]

local notation "W" => splittingFieldEtaleObject K N
local notation "Φ" => Scheme.pointSmallEtale (affineCollisionMap K Ω)
local notation "w₀" => collisionSplitChartPoint K N Ω

/-- The action on the chart point is the restriction of the field
automorphism to the splitting field. -/
theorem splitChartPoint_galoisCoverAutomorphism (σ : Ω ≃ₐ[K] Ω) :
    (Φ).fiber.map (galoisCoverAutomorphism K N (AlgEquiv.restrictNormalHom N σ)) (w₀) =
      (affineEtalePointHom K Ω σ).hom.app (W) (w₀) := by
  rw [affineEtalePointHom_app]
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (algebraMap N Ω)) ≫
      Spec.map (CommRingCat.ofHom (AlgEquiv.restrictNormalHom N σ).toRingHom) =
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap N Ω))
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact σ.restrictNormal_commutes N

/-- Pulling back a section by the chart automorphism gives the germ
obtained by acting on its original germ. -/
@[reassoc]
theorem splittingFieldGermMap_galoisCoverAutomorphism
    {A : Type w} [Category.{v} A] [HasColimitsOfSize.{u, u} A]
    (F : Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology A) (σ : Ω ≃ₐ[K] Ω) :
    F.obj.map (galoisCoverAutomorphism K N (AlgEquiv.restrictNormalHom N σ)).op ≫
        (Φ).toPresheafFiber (W) (w₀) F.obj =
      (Φ).toPresheafFiber (W) (w₀) F.obj ≫ (affineEtaleStalkAction K Ω A σ).asHom.app F := by
  rw [(Φ).toPresheafFiber_w, splitChartPoint_galoisCoverAutomorphism,
    affineEtaleStalkAction_germ]

end

end HodgeConjecture
