module

public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionSectionInvariants
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleCohomologyComparison
public import GaloisObstructionTheory.Hodge.SheafCohomology.SplitConstantChartSections

public section

/-!
# The degree-zero étale comparison for the affine collision

The cohomology of the constant sheaf in degree zero is the fixed part of
the sheet-pair permutation module. The comparison transports the actual
small étale diagonal projector.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped CollisionIdeals MonoidAlgebra

universe u

noncomputable section

variable (R K L N Ω : Type u) [CommRing R] [Field K] [Field L] [Field N] [Field Ω]
  [Algebra K L] [Algebra K N] [Algebra K Ω] [Algebra N Ω] [IsScalarTower K N Ω]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [FiniteDimensional K N] [IsGalois K N] [IsNormalClosure K L N] [IsSepClosed Ω]

local notation "X" => Spec (CommRingCat.of (CollisionAlgebra K L))
local notation "p" => affineCollisionMap K (CollisionAlgebra K L)
local notation "q" => affineCollisionMap K Ω
local notation "Φ" => Scheme.pointSmallEtale (q)
local notation "W" => splittingFieldEtaleObject K N
local notation "w₀" => collisionSplitChartPoint K N Ω
local notation "F₀" => Functor.obj (constantSheaf (Scheme.smallEtaleTopology (X)) (ModuleCat R))
  (ModuleCat.of R R)
local notation "F" => Functor.obj (Scheme.etalePushforward (p) (ModuleCat R)) F₀
local notation "Pairs" => (L →ₐ[K] N) × (L →ₐ[K] N)
local notation "ρ" => Representation.ofMulAction R (N ≃ₐ[K] N) (Pairs)
local notation "A" => affineCollisionEtaleSheafProjector K L F₀
local notation "H₀" => etaleModuleCohomologyFunctor (X) R 0

/-- On the normal-closure chart, sections of the constant pushforward
identify with its geometric stalk by the germ map. -/
theorem isIso_collisionSplitChartGerm : IsIso ((Φ).toPresheafFiber (W) (w₀) (F).obj) := by
  let : Subsingleton (W).left := by
    change Subsingleton (PrimeSpectrum N)
    infer_instance
  let : ∀ x : (Φ).fiber.obj (Scheme.Etale.mk (p)),
      IsOpenImmersion (prod.lift (collisionEtaleSplitChart K L N Ω x) (𝟙 _)).left :=
    collisionEtaleSplitChartGraph_isOpenImmersion K L N Ω
  exact isIso_splitConstantChartGerm (p) (q) (w₀) (ModuleCat.of R R)
    (collisionEtaleSplitChart K L N Ω) (collisionEtaleSplitChart_point K L N Ω)
    (collisionEtaleSplitChartGraph_cover K L N Ω) (collisionEtaleSplitChartGraph_disjoint K L N Ω)

variable [Normal K Ω]

/-- Étale degree-zero cohomology of the affine collision with constant
coefficients is the fixed part of its sheet-pair permutation module. -/
def collisionEtaleH0EquivInvariants : (H₀).obj F₀ ≃+ (ρ).invariants := by
  exact (etaleH0ModuleSectionsEquiv (X) R F₀).trans
    ((etalePushforwardGlobalSectionsIso (p) F₀).symm.toLinearEquiv.toAddEquiv.trans
      (collisionBaseSectionsEquivInvariants R K L N Ω
        (isIso_collisionSplitChartGerm R K L N Ω)).toAddEquiv)

/-- The degree-zero comparison carries the actual sheaf projector to the
diagonal projector on fixed vectors. -/
theorem collisionEtaleH0EquivInvariants_projector (v : (H₀).obj F₀) :
    collisionEtaleH0EquivInvariants R K L N Ω ((H₀).map (A) v) =
      collisionInvariantProjector R K L N (collisionEtaleH0EquivInvariants R K L N Ω v) := by
  let hChart := isIso_collisionSplitChartGerm R K L N Ω
  let e := etaleH0ModuleSectionsEquiv (X) R F₀
  let t := etalePushforwardGlobalSectionsIso (p) F₀
  let a := (Scheme.etalePushforward (p) (ModuleCat.{u} R)).map (A)
  let w := t.inv (e v)
  change collisionBaseSectionsEquivInvariants R K L N Ω hChart (t.inv (e ((H₀).map (A) v))) =
    collisionInvariantProjector R K L N (collisionBaseSectionsEquivInvariants R K L N Ω hChart w)
  rw [← collisionBaseSectionsEquivInvariants_projector]
  congr 1
  apply t.toLinearEquiv.injective
  have h := ConcreteCategory.congr_hom (etalePushforwardGlobalSectionsIso_naturality (p) (A)) w
  change t.hom (a.hom.app _ w) = (A).hom.app _ (t.hom w) at h
  have hw : t.hom w = e v := ModuleCat.hom_inv_apply t (e v)
  change t.hom (t.inv (e ((H₀).map (A) v))) = t.hom (a.hom.app _ w)
  rw [ModuleCat.hom_inv_apply, h, hw]
  exact etaleH0ModuleSectionsEquiv_naturality (X) R (A) v

end

end HodgeConjecture
