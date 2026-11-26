module

public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionStalkProjector
public import GaloisObstructionTheory.Hodge.SheafCohomology.GaloisCoverDescent
public import GaloisObstructionTheory.Hodge.SheafCohomology.GaloisCoverGermAction
public import Mathlib.RepresentationTheory.Invariants

public section

/-!
# Degree-zero descent for the collision sheaf

Global sections of the constant finite pushforward descend along the
finite Galois splitting cover. Evaluation on germs carries the descended
sections to fixed vectors of the sheet-pair representation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped CollisionIdeals MonoidAlgebra

universe u

noncomputable section

variable (R K L N Ω : Type u) [CommRing R] [Field K] [Field L] [Field N] [Field Ω]
  [Algebra K L] [Algebra K N] [Algebra K Ω] [Algebra N Ω] [IsScalarTower K N Ω]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [FiniteDimensional K N] [IsGalois K N] [IsNormalClosure K L N] [IsSepClosed Ω]

local notation "S" => Spec (CommRingCat.of K)
local notation "X" => Spec (CommRingCat.of (CollisionAlgebra K L))
local notation "p" => affineCollisionMap K (CollisionAlgebra K L)
local notation "Φ" => Scheme.pointSmallEtale (affineCollisionMap K Ω)
local notation "T" => Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "hT" => MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale) (S)
local notation "W" => splittingFieldEtaleObject K N
local notation "w₀" => collisionSplitChartPoint K N Ω
local notation "F₀" => Functor.obj (constantSheaf (Scheme.smallEtaleTopology (X)) (ModuleCat R))
  (ModuleCat.of R R)
local notation "F" => Functor.obj (Scheme.etalePushforward (p) (ModuleCat R)) F₀
local notation "B" => collisionGeometricStalkBasisIso R K L N Ω
local notation "Pairs" => (L →ₐ[K] N) × (L →ₐ[K] N)
local notation "ρ" => Representation.ofMulAction R (N ≃ₐ[K] N) (Pairs)
local notation "P" => sheetPermutationProjector (G := N ≃ₐ[K] N) R (galoisDiagonalSheetPairs K L N)
  (galoisDiagonalSheetPairs_invariant K L N)
local notation "A" => affineCollisionEtaleSheafProjector K L F₀

omit [Field Ω] [Algebra K Ω] [Algebra N Ω] [IsScalarTower K N Ω] [IsSepClosed Ω]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [FiniteDimensional K N] [IsGalois K N]
  [IsNormalClosure K L N] in
/-- The diagonal permutation projector preserves the fixed submodule. -/
def collisionInvariantProjector : (ρ).invariants →ₗ[R] (ρ).invariants :=
  ((P).hom.toLinearMap.comp (ρ).invariants.subtype).codRestrict _ (by
    intro v σ
    change (ρ) σ ((P).hom v.val) = (P).hom v.val
    have hv : (ρ) σ v.val = v.val := v.property σ
    have hp := Representation.IntertwiningMap.isIntertwining (ρ) (ρ) (P).hom σ v.val
    exact hp.symm.trans (congrArg (P).hom hv))

local notation "germ" => GrothendieckTopology.Point.toPresheafFiber (Φ) (W) (w₀)
  (Functor.obj (sheafToPresheaf (Scheme.smallEtaleTopology (S)) (ModuleCat R)) F)

private def chartSectionsToPermutation (h : IsIso (germ)) : (F).obj.obj (op (W)) ≃ₗ[R] R[Pairs] :=
  letI := h
  (asIso (germ) ≪≫ (B).symm).toLinearEquiv

private theorem chartSectionsToPermutation_toStalk (hgerm : IsIso (germ)) (v : (F).obj.obj (op (W))) :
    (B).hom (chartSectionsToPermutation R K L N Ω hgerm v) = (germ) v := by
  change (B).hom ((B).inv ((germ) v)) = _
  exact ConcreteCategory.congr_hom (B).inv_hom_id ((germ) v)

variable [Normal K Ω]

private theorem chartSectionsToPermutation_action (hgerm : IsIso (germ))
    (σ : N ≃ₐ[K] N) (v : (F).obj.obj (op (W))) :
    chartSectionsToPermutation R K L N Ω hgerm ((F).obj.map (galoisCoverAutomorphism K N σ).op v) =
      (ρ) σ (chartSectionsToPermutation R K L N Ω hgerm v) := by
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective Ω σ
  apply (B).toLinearEquiv.injective
  change (B).hom (chartSectionsToPermutation R K L N Ω hgerm
      ((F).obj.map (galoisCoverAutomorphism K N σ).op v)) =
    (B).hom ((ρ) σ (chartSectionsToPermutation R K L N Ω hgerm v))
  rw [chartSectionsToPermutation_toStalk]
  let t := chartSectionsToPermutation R K L N Ω hgerm v
  let act := (affineEtaleStalkAction K Ω (ModuleCat.{u} R) τ).asHom.app F
  have h₁ := ConcreteCategory.congr_hom (splittingFieldGermMap_galoisCoverAutomorphism K N Ω F τ) v
  change (germ) ((F).obj.map (galoisCoverAutomorphism K N
      (AlgEquiv.restrictNormalHom N τ)).op v) = act ((germ) v) at h₁
  have h₂ := ConcreteCategory.congr_hom (collisionGeometricStalkBasisIso_equivariant R K L N Ω τ) t
  change (B).hom ((ρ) (AlgEquiv.restrictNormalHom N τ) t) = act ((B).hom t) at h₂
  rw [hτ] at h₁ h₂
  have ht : (B).hom t = (germ) v := chartSectionsToPermutation_toStalk R K L N Ω hgerm v
  rw [ht] at h₂
  exact h₁.trans h₂.symm

/-- Base sections correspond to the invariant vectors by restriction to
the splitting field and the germ comparison on that chart. -/
def collisionBaseSectionsEquivInvariants (h : IsIso (germ)) :
    (F).obj.obj (op (T)) ≃ₗ[R] (ρ).invariants := by
  let e := chartSectionsToPermutation R K L N Ω h
  let U := coverInvariantSections F (galoisCoverAutomorphism K N)
  have he : U.map e.toLinearMap = (ρ).invariants := by
    ext v
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [Submodule.mem_map_equiv]
    change e.symm (e w) ∈ U ↔ e w ∈ (ρ).invariants
    rw [LinearEquiv.symm_apply_apply]
    constructor
    · intro hw σ
      exact (chartSectionsToPermutation_action R K L N Ω h σ w).symm.trans
        (congrArg e (hw σ))
    · intro hw σ
      apply e.injective
      exact (chartSectionsToPermutation_action R K L N Ω h σ w).trans (hw σ)
  exact (finiteGaloisCoverRestrictionEquiv K N R F).trans (e.ofSubmodules U _ he)

/-- The image in the actual stalk is the germ of the original section. -/
theorem collisionBaseSectionsEquivInvariants_toStalk (hgerm : IsIso (germ))
    (v : (F).obj.obj (op (T))) :
    (B).hom (collisionBaseSectionsEquivInvariants R K L N Ω hgerm v).val =
      (Φ).toPresheafFiber (T) ((Φ).fiber.map ((hT).from (W)) (w₀)) (F).obj v := by
  unfold collisionBaseSectionsEquivInvariants
  simp only [LinearEquiv.trans_apply, LinearEquiv.ofSubmodules_apply,
    finiteGaloisCoverRestrictionEquiv_apply]
  exact (chartSectionsToPermutation_toStalk R K L N Ω hgerm
    ((F).obj.map ((hT).from (W)).op v)).trans
      (ConcreteCategory.congr_hom ((Φ).toPresheafFiber_w ((hT).from (W)) (w₀) (F).obj) v)

/-- The section-to-invariants comparison intertwines the map of global
sections of the clopen projector with the invariant permutation projector. -/
theorem collisionBaseSectionsEquivInvariants_projector (hgerm : IsIso (germ))
    (v : (F).obj.obj (op (T))) :
    collisionBaseSectionsEquivInvariants R K L N Ω hgerm
        (((Scheme.etalePushforward (p) (ModuleCat R)).map (A)).hom.app (op (T)) v) =
      collisionInvariantProjector R K L N (collisionBaseSectionsEquivInvariants R K L N Ω hgerm v) := by
  apply Subtype.ext
  change (collisionBaseSectionsEquivInvariants R K L N Ω hgerm _).val =
    (P).hom (collisionBaseSectionsEquivInvariants R K L N Ω hgerm v).val
  apply (B).toLinearEquiv.injective
  let a := (Scheme.etalePushforward (p) (ModuleCat.{u} R)).map (A)
  let x := (Φ).fiber.map ((hT).from (W)) (w₀)
  change (B).hom (collisionBaseSectionsEquivInvariants R K L N Ω hgerm (a.hom.app (op (T)) v)).val =
    (B).hom ((P).hom (collisionBaseSectionsEquivInvariants R K L N Ω hgerm v).val)
  have hp := ConcreteCategory.congr_hom (collisionGeometricStalkBasisIso_projector R K L N Ω)
    (collisionBaseSectionsEquivInvariants R K L N Ω hgerm v).val
  change (B).hom ((P).hom (collisionBaseSectionsEquivInvariants R K L N Ω hgerm v).val) =
    (Φ).sheafFiber.map a ((B).hom (collisionBaseSectionsEquivInvariants R K L N Ω hgerm v).val) at hp
  rw [hp, collisionBaseSectionsEquivInvariants_toStalk, collisionBaseSectionsEquivInvariants_toStalk]
  exact (ConcreteCategory.congr_hom ((Φ).toPresheafFiber_naturality a.hom (T) x) v).symm

end

end HodgeConjecture
