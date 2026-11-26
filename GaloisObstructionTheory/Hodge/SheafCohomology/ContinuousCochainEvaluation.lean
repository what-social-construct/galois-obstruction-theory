module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

public section

/-!
# Evaluation of homogeneous continuous cochains

For a locally compact group, the twisted translation action on each iterated
continuous function space is jointly continuous. An invariant function in
the last such space is determined by its value at the group identity.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open CategoryTheory TopRep ContinuousCohomology

universe u v w

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def coindEvaluation (V : TopRep k G)
    (hV : Continuous (fun a : G × V ↦ V.ρ a.1 a.2)) :
    V.ρ.coind₁.invariants ≃ₗ[k] V where
  toFun b := b.val 1
  invFun x := ⟨⟨fun g ↦ V.ρ g x, hV.comp (continuous_id.prodMk continuous_const)⟩, by
    apply (ContRepresentation.mem_invariants _).mpr
    intro g
    ext y
    simp only [ContRepresentation.coind₁_apply_apply, ContinuousMap.coe_mk]
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]⟩
  left_inv b := by
    apply Subtype.ext
    ext g
    have h := congrArg (fun c : C(G, V) ↦ c g)
      ((ContRepresentation.mem_invariants b.val).mp b.property g)
    simpa only [ContRepresentation.coind₁_apply_apply, inv_mul_cancel,
      ContinuousMap.coe_mk] using h
  right_inv x := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [LocallyCompactSpace G]

private theorem coindAction_continuous {A : Type w} [AddCommGroup A] [Module k A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul k A]
    (ρ : ContRepresentation k G A) (hρ : Continuous (fun a : G × A ↦ ρ a.1 a.2)) :
    Continuous (fun a : G × C(G, A) ↦ ρ.coind₁ a.1 a.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun a : (G × C(G, A)) × G ↦ ρ a.1.1 (a.1.2 (a.1.1⁻¹ * a.2)))
  exact hρ.comp (continuous_fst.fst.prodMk
    (continuous_fst.snd.eval (continuous_fst.fst.inv.mul continuous_snd)))

/-- The twisted translation action remains jointly continuous at every
stage of the continuous resolution. -/
theorem resolutionX_action_continuous (V : TopRep k G)
    (hV : Continuous (fun a : G × V ↦ V.ρ a.1 a.2)) (n : ℕ) :
    Continuous (fun a : G × resolutionX V n ↦ (resolutionX V n).ρ a.1 a.2) := by
  induction n with
  | zero => exact hV
  | succ n ih => exact coindAction_continuous (resolutionX V n).ρ ih

/-- In degree `n`, evaluate the invariant homogeneous cochain at `1` to
obtain a continuous function of the remaining `n` variables. -/
def continuousCochainEvaluation (V : TopRep k G)
    (hV : Continuous (fun a : G × V ↦ V.ρ a.1 a.2)) (n : ℕ) :
    (homogeneousCochains V).X n ≃ₗ[k] resolutionX V n := by
  exact coindEvaluation (resolutionX V n) (resolutionX_action_continuous V hV n)

@[simp]
theorem continuousCochainEvaluation_apply (V : TopRep k G)
    (hV : Continuous (fun a : G × V ↦ V.ρ a.1 a.2)) (n : ℕ)
    (x : (homogeneousCochains V).X n) :
    continuousCochainEvaluation V hV n x = x.val 1 := by
  unfold continuousCochainEvaluation coindEvaluation
  rfl

/-- Evaluating a homogeneous cochain at the identity commutes with coefficient maps. -/
theorem continuousCochainEvaluation_naturality {V W : TopRep k G}
    (hV : Continuous (fun a : G × V ↦ V.ρ a.1 a.2))
    (hW : Continuous (fun a : G × W ↦ W.ρ a.1 a.2))
    (f : V ⟶ W) (n : ℕ) (x : (homogeneousCochains V).X n) :
    continuousCochainEvaluation W hW n
        ((cochainsMap (ContinuousMonoidHom.id G) (X := V) (Y := W) f).f n x) =
      resolutionMap (ContinuousMonoidHom.id G) (X := V) (Y := W) f n
        (continuousCochainEvaluation V hV n x) := by
  rw [cochainsMap_f, resolutionMap_succ]
  rfl

end HodgeConjecture
