module

public import GaloisObstructionTheory.Hodge.Collision.ResidueProductProjectors
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section

/-!
# Residue ranks of the clopen summand of a module

For an idempotent `e`, restriction to its clopen followed by extension by zero
has underlying module `eM`. The inclusion and projection split before base
change. Their composites identify the fibers with the original fiber where
`e` evaluates to one, and with zero where it evaluates to zero.
-/

namespace HodgeConjecture

open AlgebraicGeometry
open scoped TensorProduct

noncomputable section

variable {A : Type*} [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]

/-- The image of scalar multiplication by the clopen idempotent. -/
abbrev clopenModuleSummand (e : A) : Submodule A M :=
  LinearMap.range (e • (LinearMap.id : M →ₗ[A] M))

open scoped Pointwise in
/-- The complement of the chosen clopen generates the kernel of its projector on any module. -/
theorem ker_smul_id_of_idempotent (e : A) (he : IsIdempotentElem e) :
    LinearMap.ker (e • (LinearMap.id : M →ₗ[A] M)) =
      Ideal.span {1 - e} • (⊤ : Submodule A M) := by
  rw [Submodule.ideal_span_singleton_smul]
  ext m
  change e • m = 0 ↔ ∃ n ∈ (⊤ : Submodule A M), (1 - e) • n = m
  constructor
  · intro h
    exact ⟨m, Submodule.mem_top, by rw [sub_smul, one_smul, h, sub_zero]⟩
  · rintro ⟨n, _, rfl⟩
    rw [← mul_smul, he.mul_one_sub_self, zero_smul]

/-- Extension of scalars to the clopen quotient, regarded again as an
`A`-module, is the image of the corresponding idempotent. -/
def clopenPullPushEquiv (e : A) (he : IsIdempotentElem e) :
    ((A ⧸ Ideal.span {1 - e}) ⊗[A] M) ≃ₗ[A] clopenModuleSummand M e :=
  TensorProduct.quotTensorEquivQuotSMul M _ ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_smul_id_of_idempotent M e he).symm ≪≫ₗ
    LinearMap.quotKerEquivRange _

variable (k : Type*) [Field k] [Algebra A k]

open Classical in
/-- The residue rank of the clopen summand is the rank of the fiber on the clopen
and zero on its complement. -/
theorem finrank_clopenModuleSummand (e : A) (he : IsIdempotentElem e) :
    Module.finrank k (k ⊗[A] ↥(clopenModuleSummand M e)) =
      if algebraMap A k e = 1 then Module.finrank k (k ⊗[A] M) else 0 := by
  let f := e • (LinearMap.id : M →ₗ[A] M)
  let p := f.rangeRestrict
  let i := (LinearMap.range f).subtype
  have hpi : p ∘ₗ i = LinearMap.id := by
    ext ⟨_, m, rfl⟩
    change e • e • m = e • m
    rw [← mul_smul, he.eq]
  have hip : i ∘ₗ p = f := rfl
  let P := p.baseChange k
  let I := i.baseChange k
  have hPI : P ∘ₗ I = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hpi, LinearMap.baseChange_id]
  have hIP : I ∘ₗ P = (algebraMap A k e) • LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hip]
    simp only [f, LinearMap.baseChange_smul, LinearMap.baseChange_id]
    apply LinearMap.ext
    intro z
    exact (IsScalarTower.algebraMap_smul k e z).symm
  split_ifs with h
  · rw [h, one_smul] at hIP
    exact (LinearEquiv.ofLinearMap I P hIP hPI).finrank_eq
  · have h0 := ((IsIdempotentElem.iff_eq_zero_or_one).mp (he.map (algebraMap A k))).resolve_right h
    rw [h0, zero_smul] at hIP
    have hz (z : k ⊗[A] ↥(clopenModuleSummand M e)) : z = 0 := by
      have h₁ : P (I z) = z := LinearMap.congr_fun hPI z
      have h₂ : I (P (I z)) = 0 := LinearMap.congr_fun hIP (I z)
      rw [h₁] at h₂
      rw [← h₁, h₂, map_zero]
    let : Subsingleton (k ⊗[A] ↥(clopenModuleSummand M e)) := ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
    exact Module.finrank_zero_of_subsingleton

end

end HodgeConjecture
