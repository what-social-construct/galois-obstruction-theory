module

public import GaloisObstructionTheory.Hodge.SheafCohomology.AbsoluteGaloisCompactness
public import Mathlib.Topology.CompactOpen

public section

/-!
# Continuous functions on the absolute Galois group

A continuous function to a discrete space is constant on the cosets of
the subgroup fixing some finite Galois subextension.
-/

set_option autoImplicit false

namespace HodgeConjecture

open IntermediateField
open scoped Pointwise Topology

universe u v

variable (K : Type u) [Field K]

local notation "Ω" => AlgebraicClosure K
local notation "G" => ((Ω) ≃ₐ[K] (Ω))

/-- Finite Galois subextensions give a neighborhood basis of the identity.
Fixing the separable part of a finite field also fixes its purely inseparable part. -/
private theorem exists_finiteGalois_fixingSubgroup_subset (S : Set G) (hS : S ∈ 𝓝 1) :
    ∃ N : FiniteGaloisIntermediateField K (Ω), (N.fixingSubgroup : Set G) ⊆ S := by
  obtain ⟨E, hE, hES⟩ := (krullTopology_mem_nhds_one_iff K (Ω) S).mp hS
  let T := separableClosure K E
  let i : T →ₐ[K] (Ω) := E.val.comp T.val
  let N : FiniteGaloisIntermediateField K (Ω) := ⟨normalClosure K T (Ω)⟩
  refine ⟨N, ?_⟩
  intro σ hσ
  apply hES
  change σ ∈ N.toIntermediateField.fixingSubgroup at hσ
  change σ ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  have h : σ.toAlgHom.comp E.val = E.val := by
    apply IsPurelyInseparable.injective_restrictDomain T E K (Ω)
    ext y
    change σ.toAlgHom (i y) = i y
    exact hσ (i y) (i.fieldRange_le_normalClosure ⟨y, rfl⟩)
  exact DFunLike.congr_fun h ⟨x, hx⟩

variable {M : Type v} [TopologicalSpace M] [DiscreteTopology M]

/-- Every continuous function from the absolute Galois group to a discrete
space factors through restriction to a finite Galois subextension. -/
theorem absoluteGaloisContinuousFunction_exists_finiteGaloisFactor
    (f : C(Field.absoluteGaloisGroup K, M)) :
    ∃ (N : FiniteGaloisIntermediateField K (Ω)) (a : (N ≃ₐ[K] N) → M),
      ∀ σ : Field.absoluteGaloisGroup K, a (AlgEquiv.restrictNormalHom N.toIntermediateField σ) = f σ := by
  classical
  let : CompactSpace G := absoluteGaloisGroupCompactSpace K
  let f₀ : C(G, M) := f
  change ∃ (N : FiniteGaloisIntermediateField K (Ω)) (a : (N ≃ₐ[K] N) → M),
    ∀ σ : G, a (AlgEquiv.restrictNormalHom N.toIntermediateField σ) = f₀ σ
  have hlocal (σ : G) : ∃ N : FiniteGaloisIntermediateField K (Ω),
      ∀ τ ∈ (N.fixingSubgroup : Set G), f₀ (σ * τ) = f₀ σ := by
    let S : Set G := (fun τ : G ↦ f₀ (σ * τ)) ⁻¹' {f₀ σ}
    have hS : IsOpen S := (isOpen_discrete {f₀ σ}).preimage
      (f₀.continuous.comp (continuous_const.mul continuous_id))
    exact exists_finiteGalois_fixingSubgroup_subset K S (hS.mem_nhds (by simp [S]))
  choose N hN using hlocal
  let U (σ : G) : Set G := σ • ((N σ).fixingSubgroup : Set G)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U
    (fun σ ↦ (N σ).fixingSubgroup_isOpen.leftCoset σ) (by
      intro σ _
      exact Set.mem_iUnion.mpr ⟨σ, 1, (N σ).fixingSubgroup.one_mem, mul_one σ⟩)
  let P := T.sup N
  let r : G →* (P ≃ₐ[K] P) := AlgEquiv.restrictNormalHom P.toIntermediateField
  have hconst (σ τ : G) (hστ : r σ = r τ) : f₀ σ = f₀ τ := by
    have hd : σ⁻¹ * τ ∈ (P.fixingSubgroup : Set G) := by
      change σ⁻¹ * τ ∈ P.toIntermediateField.fixingSubgroup
      rw [← IntermediateField.restrictNormalHom_ker]
      change r (σ⁻¹ * τ) = 1
      rw [map_mul, map_inv, hστ, inv_mul_cancel]
    obtain ⟨x, hx, b, hb, hxb⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ σ))
    have hle : N x ≤ P := Finset.le_sup hx
    have hd' : σ⁻¹ * τ ∈ ((N x).fixingSubgroup : Set G) :=
      IntermediateField.fixingSubgroup_le ((FiniteGaloisIntermediateField.le_iff _ _).mp hle) hd
    change x * b = σ at hxb
    calc
      f₀ σ = f₀ x := hxb ▸ hN x b hb
      _ = f₀ (x * (b * (σ⁻¹ * τ))) := (hN x _ ((N x).fixingSubgroup.mul_mem hb hd')).symm
      _ = f₀ τ := by rw [← mul_assoc, hxb, mul_inv_cancel_left]
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (Ω)
  obtain ⟨s, hs⟩ := hr.hasRightInverse
  exact ⟨P, f₀ ∘ s, fun σ ↦ hconst (s (r σ)) σ (hs (r σ))⟩

end HodgeConjecture
