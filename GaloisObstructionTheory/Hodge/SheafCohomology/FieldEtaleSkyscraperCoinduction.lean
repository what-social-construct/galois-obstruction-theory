module

public import GaloisObstructionTheory.Hodge.SheafCohomology.AbsoluteGaloisCompactness
public import GaloisObstructionTheory.Hodge.SheafCohomology.AbsoluteGaloisContinuousFunctions
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleSkyscraperChart
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleStalkContinuity

public section

/-!
# The stalk of the skyscraper sheaf and continuous coinduction

Evaluation along the orbit of the geometric point gives continuous
functions on the absolute Galois group with values in a discrete module.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section

private theorem compactOpen_discreteTopology {X Y : Type u} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [DiscreteTopology Y] : DiscreteTopology C(X, Y) := by
  classical
  refine discreteTopology_iff_isOpen_singleton.mpr fun f ↦ ?_
  let V (a : Set.range f) : Set C(X, Y) := {g | Set.MapsTo g (f ⁻¹' {a.val}) {a.val}}
  have : Finite (Set.range f) := (isCompact_range f.continuous).finite_of_discrete
  have hV : IsOpen (⋂ a, V a) := isOpen_iInter_of_finite fun a ↦
    ContinuousMap.isOpen_setOfPred_mapsTo
      ((isClosed_singleton.preimage f.continuous).isCompact) (isOpen_discrete _)
  have heq : (⋂ a, V a) = {f} := by
    ext g
    constructor
    · intro hg
      refine Set.mem_singleton_iff.mpr (ContinuousMap.ext fun x ↦ ?_)
      exact Set.mem_singleton_iff.mp ((Set.mem_iInter.mp hg ⟨f x, ⟨x, rfl⟩⟩)
        (Set.mem_singleton (f x)))
    · rintro rfl
      exact Set.mem_iInter.mpr fun _ _ hx ↦ hx
  rwa [heq] at hV

variable (K R : Type u) [Field K] [CommRing R] [TopologicalSpace R] [DiscreteTopology R]

local notation "Ω" => AlgebraicClosure K
local notation "G" => Field.absoluteGaloisGroup K
local notation "Φ" => Scheme.pointSmallEtale (affineCollisionMap K (Ω))

/-- An ordinary coefficient module with the discrete topology and trivial action. -/
@[expose] def fieldEtaleDiscreteTrivialRep (M : ModuleCat.{u} R) : TopRep.{u} R (G) := by
  letI : TopologicalSpace (↑M : Type u) := ⊥
  letI : DiscreteTopology (↑M : Type u) := ⟨rfl⟩
  letI : IsTopologicalAddGroup (↑M : Type u) :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  letI : ContinuousSMul R (↑M : Type u) := ⟨continuous_of_discreteTopology⟩
  exact TopRep.of (ContRepresentation.trivial R (G) (↑M : Type u))

instance (M : ModuleCat.{u} R) : DiscreteTopology (fieldEtaleDiscreteTrivialRep K R M) := ⟨rfl⟩

instance (M : ModuleCat.{u} R) : DiscreteTopology (fieldEtaleDiscreteTrivialRep K R M).coind₁ := by
  change DiscreteTopology C(G, fieldEtaleDiscreteTrivialRep K R M)
  exact compactOpen_discreteTopology

local notation "Sky" => fieldEtaleSkyscraperSheaf K (Ω) R
local notation "V[" M "]" => fieldEtaleStalkTopRepObj K R ((Sky) M)
local notation "T[" M "]" => fieldEtaleDiscreteTrivialRep K R M
local notation "ε[" M "]" => NatTrans.app (Adjunction.counit (fieldEtaleSkyscraperAdjunction K (Ω) R)) M

/-- Evaluate all translates of a germ through the stalk–skyscraper counit. -/
private def skyscraperOrbitEvaluation (M : ModuleCat.{u} R) : V[M] →ₗ[R] C(G, T[M]) where
  toFun a := ⟨fun τ ↦ ε[M] ((V[M]).ρ τ⁻¹ a), by
    let eval : V[M] → T[M] := fun b ↦ ε[M] b
    have hε : Continuous eval := continuous_of_discreteTopology
    exact hε.comp ((fieldEtaleStalk_action_continuous K R ((Sky) M)).comp
      (continuous_inv.prodMk continuous_const))⟩
  map_add' a b := ContinuousMap.ext fun τ ↦ by
    change ε[M] ((V[M]).ρ τ⁻¹ (a + b)) = ε[M] ((V[M]).ρ τ⁻¹ a) + ε[M] ((V[M]).ρ τ⁻¹ b)
    rw [map_add]
    exact (ε[M]).hom.map_add _ _
  map_smul' r a := ContinuousMap.ext fun τ ↦ by
    change ε[M] ((V[M]).ρ τ⁻¹ (r • a)) = r • ε[M] ((V[M]).ρ τ⁻¹ a)
    rw [map_smul]
    exact (ε[M]).hom.map_smul _ _

/-- On a finite Galois chart, orbit evaluation reads the section at the
lift indexed by the inverse automorphism. -/
private theorem skyscraperOrbitEvaluation_germ (M : ModuleCat.{u} R)
    (N : FiniteGaloisIntermediateField K (Ω))
    (s : ((Sky) M).obj.obj (op (splittingFieldEtaleObject K N))) (τ : G) :
    skyscraperOrbitEvaluation K R M ((Φ).toPresheafFiber (splittingFieldEtaleObject K N)
      (collisionSplitChartPoint K N (Ω)) ((Sky) M).obj s) τ =
      fieldEtaleSkyscraperSectionsEquiv K (Ω) R M (splittingFieldEtaleObject K N) s
        (finiteGaloisChartPointEquiv K (Ω) N (AlgEquiv.restrictNormalHom N.toIntermediateField τ⁻¹)) := by
  let W := splittingFieldEtaleObject K N
  let w := collisionSplitChartPoint K N (Ω)
  let η := affineEtalePointHom K (Ω) (τ⁻¹)
  let germ := (Φ).toPresheafFiber W w ((Sky) M).obj s
  have h' := ConcreteCategory.congr_hom (affineEtaleStalkAction_germ K (Ω) (ModuleCat.{u} R)
    τ⁻¹ ((Sky) M) W w) s
  simp only [ConcreteCategory.comp_apply] at h'
  have h : (V[M]).ρ τ⁻¹ germ = (Φ).toPresheafFiber W (η.hom.app W w) ((Sky) M).obj s := by
    rw [fieldEtaleStalkTopRepObj_action, fieldEtaleStalkRepresentation_apply]
    exact h'
  change ε[M] ((V[M]).ρ τ⁻¹ germ) = _
  rw [h]
  exact (fieldEtaleSkyscraperCounit_germ K (Ω) R M W s (η.hom.app W w)).trans
    (congrArg (fieldEtaleSkyscraperSectionsEquiv K (Ω) R M W s)
      (finiteGaloisChartPointEquiv_absolute K (Ω) N τ⁻¹).symm)

private theorem skyscraperOrbitEvaluation_bijective (M : ModuleCat.{u} R) :
    Function.Bijective (skyscraperOrbitEvaluation K R M) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    change skyscraperOrbitEvaluation K R M a = 0 at ha
    obtain ⟨N, s, rfl⟩ := toPresheafFiber_exists_finiteGaloisChart K ((Sky) M).obj a
    let W := splittingFieldEtaleObject K N
    let e := fieldEtaleSkyscraperSectionsEquiv K (Ω) R M W
    have hs : s = 0 := by
      apply e.injective
      rw [map_zero]
      funext w
      obtain ⟨γ, rfl⟩ := (finiteGaloisChartPointEquiv K (Ω) N).surjective w
      obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (Ω) γ
      have h := congrArg (fun f : C(G, T[M]) ↦ f (τ⁻¹)) ha
      simp only [skyscraperOrbitEvaluation_germ, inv_inv, hτ, ContinuousMap.zero_apply] at h
      exact h
    simp only [hs, map_zero]
  · intro f
    obtain ⟨N, b, hb⟩ := absoluteGaloisContinuousFunction_exists_finiteGaloisFactor K f
    let W := splittingFieldEtaleObject K N
    let e := fieldEtaleSkyscraperSectionsEquiv K (Ω) R M W
    let i := finiteGaloisChartPointEquiv K (Ω) N
    let s := e.symm (fun w ↦ b ((i.symm w)⁻¹))
    refine ⟨(Φ).toPresheafFiber W (collisionSplitChartPoint K N (Ω)) ((Sky) M).obj s, ?_⟩
    apply ContinuousMap.ext
    intro τ
    rw [skyscraperOrbitEvaluation_germ]
    change e (e.symm (fun w ↦ b ((i.symm w)⁻¹)))
      (i (AlgEquiv.restrictNormalHom N.toIntermediateField τ⁻¹)) = f τ
    simp only [LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply, map_inv, inv_inv]
    exact hb τ

/-- The stalk of the skyscraper sheaf is coinduced from the trivial group.
The coefficient module is discrete, and the action on the continuous
function space is by inverse left translation of the argument. -/
def fieldEtaleSkyscraperCoinductionEquiv (M : ModuleCat.{u} R) :
    ContRepresentation.Equiv (V[M]).ρ (T[M]).coind₁.ρ := by
  let e : V[M] ≃ₗ[R] (T[M]).coind₁ := LinearEquiv.ofBijective
    (skyscraperOrbitEvaluation K R M) (skyscraperOrbitEvaluation_bijective K R M)
  let e' : V[M] ≃L[R] (T[M]).coind₁ :=
    { e with continuous_toFun := continuous_of_discreteTopology
             continuous_invFun := continuous_of_discreteTopology }
  refine ContRepresentation.Equiv.mk e' fun σ ↦ ?_
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousMap.ext
  intro τ
  change ε[M] ((V[M]).ρ τ⁻¹ ((V[M]).ρ σ a)) =
    ε[M] ((V[M]).ρ (σ⁻¹ * τ)⁻¹ a)
  rw [mul_inv_rev, inv_inv, map_mul]
  rfl

@[simp]
theorem fieldEtaleSkyscraperCoinductionEquiv_apply (M : ModuleCat.{u} R) (a : V[M]) (τ : G) :
    fieldEtaleSkyscraperCoinductionEquiv K R M a τ = ε[M] ((V[M]).ρ τ⁻¹ a) := by
  unfold fieldEtaleSkyscraperCoinductionEquiv
  rfl

end

end HodgeConjecture
