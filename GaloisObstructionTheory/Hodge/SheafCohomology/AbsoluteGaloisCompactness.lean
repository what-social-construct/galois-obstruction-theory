module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.PurelyInseparable.Basic

public section

/-!
# The absolute Galois group in the Krull topology

Restriction from the algebraic closure to its separable closure is a
topological group isomorphism. To check continuity of its inverse, the
stabilizer of a finite subextension is controlled by the stabilizer of
that subextension's separable part.
-/

set_option autoImplicit false

namespace HodgeConjecture

open IntermediateField
open scoped Topology

universe u

variable (K : Type u) [Field K]

local notation "Ω" => AlgebraicClosure K
local notation "Σ" => separableClosure K (Ω)

private noncomputable def restrictSeparableClosureHom :
    Field.absoluteGaloisGroup K →* ((Σ) ≃ₐ[K] (Σ)) :=
  AlgEquiv.restrictNormalHom (Σ)

private theorem restrictSeparableClosureHom_injective :
    Function.Injective (restrictSeparableClosureHom K) := by
  intro σ τ h
  apply AlgEquiv.coe_toAlgHom_injective
  apply IsPurelyInseparable.injective_restrictDomain (Σ) (Ω) K (Ω)
  ext x
  change σ.toAlgHom (x : Ω) = τ.toAlgHom (x : Ω)
  calc
    _ = ↑(restrictSeparableClosureHom K σ x) :=
      (AlgEquiv.restrictNormalHom_apply (Σ) σ x).symm
    _ = ↑(restrictSeparableClosureHom K τ x) :=
      congrArg (fun t : Σ ↦ (t : Ω)) (DFunLike.congr_fun h x)
    _ = _ := AlgEquiv.restrictNormalHom_apply (Σ) τ x

private theorem restrictSeparableClosureHom_surjective :
    Function.Surjective (restrictSeparableClosureHom K) :=
  AlgEquiv.restrictNormalHom_surjective (Ω)

private theorem exists_finite_separable_stabilizer (E : IntermediateField K (Ω))
    [FiniteDimensional K E] :
    ∃ D : IntermediateField K (Σ), FiniteDimensional K D ∧
      ∀ σ : Field.absoluteGaloisGroup K,
        restrictSeparableClosureHom K σ ∈ D.fixingSubgroup → σ ∈ E.fixingSubgroup := by
  let T := separableClosure K E
  let ι : T →ₐ[K] (Σ) :=
    (E.val.comp T.val).codRestrict (Σ).toSubalgebra
      (fun x ↦ (map_mem_separableClosure_iff E.val).mpr x.property)
  refine ⟨ι.fieldRange, Module.Finite.equiv ι.equivFieldRange.toLinearEquiv, ?_⟩
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  let f := σ.toAlgHom.comp E.val
  have h : f = E.val := by
    apply IsPurelyInseparable.injective_restrictDomain T E K (Ω)
    ext y
    have he := hσ (ι y) (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
    change σ.toAlgHom (ι y : Ω) = (ι y : Ω)
    exact (AlgEquiv.restrictNormalHom_apply (Σ) σ (ι y)).symm.trans
      (congrArg (fun t : Σ ↦ (t : Ω)) he)
  exact DFunLike.congr_fun h ⟨x, hx⟩

/-- Restricting absolute automorphisms to the separable closure is a
continuous group isomorphism for the two Krull topologies. -/
noncomputable def absoluteGaloisSeparableClosureEquiv :
    Field.absoluteGaloisGroup K ≃ₜ* ((Σ) ≃ₐ[K] (Σ)) := by
  let e := MulEquiv.ofBijective (restrictSeparableClosureHom K)
    ⟨restrictSeparableClosureHom_injective K, restrictSeparableClosureHom_surjective K⟩
  refine { toMulEquiv := e
           continuous_toFun := InfiniteGalois.restrictNormalHom_continuous (Σ)
           continuous_invFun := ?_ }
  apply continuous_of_continuousAt_one e.symm
  apply continuousAt_def.mpr
  intro V hV
  rw [map_one, krullTopology_mem_nhds_one_iff] at hV
  obtain ⟨E, hFinite, hE⟩ := hV
  obtain ⟨D, hD, hfix⟩ := exists_finite_separable_stabilizer K E
  apply (krullTopology_mem_nhds_one_iff K (Σ) _).mpr
  refine ⟨D, hD, ?_⟩
  intro τ hτ
  apply hE
  apply hfix (e.symm τ)
  change e (e.symm τ) ∈ D.fixingSubgroup
  rwa [e.apply_symm_apply]

/-- The absolute Galois group defined with the algebraic closure is compact,
including when the ground field is imperfect. -/
instance absoluteGaloisGroupCompactSpace : CompactSpace (Field.absoluteGaloisGroup K) :=
  (absoluteGaloisSeparableClosureEquiv K).symm.compactSpace

/-- The Krull topology on the absolute Galois group is Hausdorff. -/
instance absoluteGaloisGroupT2Space : T2Space (Field.absoluteGaloisGroup K) :=
  krullTopology_t2

end HodgeConjecture
