module

public import GaloisObstructionTheory.Hodge.Boundary.Different
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.FinCases

public section

/-!
# The square-zero closed fiber of the rank-three degeneration

The closed fiber has a two-dimensional square-zero ideal `M`. The
annihilator of its diagonal ideal is the image of `M ⊗ M`. Multiplication
vanishes on this four-dimensional space, so the Noether different is zero.
-/

set_option autoImplicit false

namespace HodgeConjecture.RankThreeSquareZero

open Algebra TrivSqZeroExt
open scoped TensorProduct

noncomputable section

variable (k : Type*) [Field k]

/-- The algebra of the square-zero closed fiber. -/
abbrev Model := TrivSqZeroExt k (k × k)

/-- Inclusion of tensors having a square-zero factor on both sides. -/
def mixedTensor : (k × k) ⊗[k] (k × k) →ₗ[k] CollisionAlgebra k (Model k) :=
  TensorProduct.map (inrHom k (k × k)) (inrHom k (k × k))

/-- The inclusion sends each factor to its square-zero class. -/
theorem mixedTensor_tmul (x y : k × k) :
    mixedTensor k (x ⊗ₜ[k] y) = inr x ⊗ₜ[k] inr y := by
  simp [mixedTensor, TensorProduct.map_tmul]

private theorem mixedTensor_mul_left (z : (k × k) ⊗[k] (k × k)) (x : k × k) (b : Model k) :
    mixedTensor k z * (inr x ⊗ₜ[k] b) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul x' y' => simp [mixedTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  | add z w hz hw => simp [add_mul, hz, hw]

private theorem mixedTensor_mul_right (z : (k × k) ⊗[k] (k × k)) (a : Model k) (y : k × k) :
    mixedTensor k z * (a ⊗ₜ[k] inr y) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul x' y' => simp [mixedTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  | add z w hz hw => simp [add_mul, hz, hw]

private theorem tensor_decompose (z : CollisionAlgebra k (Model k)) :
    ∃ (c : k) (u v : k × k) (w : (k × k) ⊗[k] (k × k)),
      z = c • (1 : CollisionAlgebra k (Model k)) + (inr u ⊗ₜ[k] (1 : Model k)) +
        ((1 : Model k) ⊗ₜ[k] inr v) + mixedTensor k w := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    induction a using TrivSqZeroExt.ind with
    | inl_add_inr a u =>
      induction b using TrivSqZeroExt.ind with
      | inl_add_inr b v =>
        refine ⟨a * b, b • u, a • v, u ⊗ₜ[k] v, ?_⟩
        have hinl (r : k) : (inl r : Model k) = r • (1 : Model k) := by
          rw [← algebraMap_eq_inl, Algebra.algebraMap_eq_smul_one]
        simp only [mixedTensor_tmul, inr_smul, hinl, TensorProduct.add_tmul,
          TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          smul_add, smul_smul, ← Algebra.TensorProduct.one_def, mul_comm b a]
        abel
  | add z w hz hw =>
    obtain ⟨c, u, v, a, hz⟩ := hz
    obtain ⟨d, p, q, b, hw⟩ := hw
    refine ⟨c + d, u + p, v + q, a + b, ?_⟩
    rw [hz, hw, add_smul, inr_add, inr_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
      map_add]
    abel

private def degreeLeft : CollisionAlgebra k (Model k) →ₗ[k] k × k :=
  (TensorProduct.rid k (k × k)).toLinearMap ∘ₗ
    TensorProduct.map (sndHom k (k × k)) (fstHom k k (k × k)).toLinearMap

private theorem degreeLeft_tmul (a b : Model k) :
    degreeLeft k (a ⊗ₜ[k] b) = b.fst • a.snd := by
  simp [degreeLeft, TensorProduct.map_tmul]

private theorem pair_tensor_eq_zero (u v : k × k)
    (h : ∀ m : k × k, m ⊗ₜ[k] v = u ⊗ₜ[k] m) : u = 0 ∧ v = 0 := by
  let fstTensor := (TensorProduct.lid k (k × k)).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.fst k k k) (LinearMap.id : (k × k) →ₗ[k] (k × k))
  let sndTensor := (TensorProduct.lid k (k × k)).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.snd k k k) (LinearMap.id : (k × k) →ₗ[k] (k × k))
  have h₁ : v = u.1 • ((1, 0) : k × k) := by
    simpa [fstTensor, TensorProduct.map_tmul] using congrArg fstTensor (h (1, 0))
  have h₂ : v = u.2 • ((0, 1) : k × k) := by
    simpa [sndTensor, TensorProduct.map_tmul] using congrArg sndTensor (h (0, 1))
  have hv₁ : v.1 = 0 := by simpa using congrArg Prod.fst h₂
  have hv₂ : v.2 = 0 := by simpa using congrArg Prod.snd h₁
  exact ⟨Prod.ext (by simpa [hv₁] using (congrArg Prod.fst h₁).symm)
    (by simpa [hv₂] using (congrArg Prod.snd h₂).symm), Prod.ext hv₁ hv₂⟩

private theorem diagonalDifference_mem (m : k × k) :
    (inr m ⊗ₜ[k] (1 : Model k) - (1 : Model k) ⊗ₜ[k] inr m) ∈
      collisionObstructionIdeal k (Model k) := by
  change collisionMultiplication k (Model k) _ = 0
  simp

/-- The intrinsic diagonal annihilator consists of the tensors in `M ⊗ M`. -/
theorem mem_diagonalAnnihilator_iff (z : CollisionAlgebra k (Model k)) :
    z ∈ collisionOffDiagonalIdeal k (Model k) ↔ z ∈ LinearMap.range (mixedTensor k) := by
  rw [collisionOffDiagonalIdeal_eq_annihilator, Submodule.mem_annihilator]
  constructor
  · intro hz
    obtain ⟨c, u, v, w, rfl⟩ := tensor_decompose k z
    have hkill (m : k × k) :
        c • (inr m ⊗ₜ[k] (1 : Model k) - (1 : Model k) ⊗ₜ[k] inr m) +
          (inr m ⊗ₜ[k] inr v - inr u ⊗ₜ[k] inr m) = 0 := by
      have h := hz _ (diagonalDifference_mem k m)
      simp only [smul_eq_mul, add_mul, smul_mul_assoc, one_mul, mul_sub,
        Algebra.TensorProduct.tmul_mul_tmul, inr_mul_inr, mul_one,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        mixedTensor_mul_left, mixedTensor_mul_right, add_zero] at h
      rw [smul_sub]
      exact Eq.trans (by abel) h
    have hc : c = 0 := by
      have h : c • ((1, 0) : k × k) = 0 := by
        simpa [degreeLeft_tmul] using congrArg (degreeLeft k) (hkill (1, 0))
      simpa using congrArg Prod.fst h
    have hparts (m : k × k) : m ⊗ₜ[k] v = u ⊗ₜ[k] m := by
      have hm : (inr m : Model k) ⊗ₜ[k] (inr v : Model k) = inr u ⊗ₜ[k] inr m := by
        simpa [hc, sub_eq_zero] using hkill m
      simpa [TensorProduct.map_tmul] using congrArg
        (TensorProduct.map (sndHom k (k × k)) (sndHom k (k × k))) hm
    obtain ⟨rfl, rfl⟩ := pair_tensor_eq_zero k u v hparts
    exact ⟨w, by simp [hc]⟩
  · rintro ⟨w, rfl⟩
    intro a ha
    change a ∈ KaehlerDifferential.ideal k (Model k) at ha
    change mixedTensor k w * a = 0
    rw [← KaehlerDifferential.span_range_eq_ideal] at ha
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by simp [mul_add, hx, hy])
      (fun a x _ hx ↦ by simp [smul_eq_mul, mul_left_comm, hx]) ha
    rintro _ ⟨b, rfl⟩
    induction b using TrivSqZeroExt.ind with
    | inl_add_inr r m =>
      have hinl : (inl r : Model k) = r • (1 : Model k) := by
        rw [← algebraMap_eq_inl, Algebra.algebraMap_eq_smul_one]
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, hinl, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', add_sub_add_left_eq_sub, mul_sub,
        mixedTensor_mul_left, mixedTensor_mul_right, sub_self]

/-- The Noether different vanishes on the square-zero closed fiber. -/
theorem noetherDifferent_eq_bot : collisionNoetherDifferentIdeal k (Model k) = ⊥ := by
  change (collisionOffDiagonalIdeal k (Model k)).map
    (collisionMultiplication k (Model k)).toRingHom = ⊥
  rw [Ideal.map_eq_bot_iff_le_ker]
  intro z hz
  obtain ⟨w, rfl⟩ := (mem_diagonalAnnihilator_iff k z).mp hz
  clear hz
  change collisionMultiplication k (Model k) (mixedTensor k w) = 0
  induction w using TensorProduct.inductionOn with
  | tmul x y => simp [mixedTensor_tmul]
  | add x y hx hy => simp [hx, hy]

/-- The closed-fiber diagonal annihilator has dimension four. -/
theorem diagonalAnnihilator_finrank :
    Module.finrank k ((collisionOffDiagonalIdeal k (Model k)).restrictScalars k) = 4 := by
  have hinj : Function.Injective (mixedTensor k) := by
    apply Function.LeftInverse.injective
      (g := TensorProduct.map (sndHom k (k × k)) (sndHom k (k × k)))
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul u v => simp [mixedTensor_tmul, TensorProduct.map_tmul]
    | add u v hu hv => simp [hu, hv]
  have hrange : LinearMap.range (mixedTensor k) =
      (collisionOffDiagonalIdeal k (Model k)).restrictScalars k := by
    ext z
    exact (mem_diagonalAnnihilator_iff k z).symm
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]
  simp [Module.finrank_prod]

/-- The tensor `u ⊗ v` belongs to the closed-fiber diagonal annihilator and
is moved by interchanging the tensor factors. -/
theorem exists_annihilator_ne_swap :
    ∃ z : CollisionAlgebra k (Model k), z ∈ collisionOffDiagonalIdeal k (Model k) ∧
      Algebra.TensorProduct.comm k (Model k) (Model k) z ≠ z := by
  refine ⟨mixedTensor k ((1, 0) ⊗ₜ[k] (0, 1)),
    (mem_diagonalAnnihilator_iff k _).mpr ⟨_, rfl⟩, ?_⟩
  intro h
  let first := (LinearMap.fst k k k).comp (sndHom k (k × k))
  let second := (LinearMap.snd k k k).comp (sndHom k (k × k))
  let coordinate := (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map first second
  have hwitness : (0 : k) = 1 := by
    simpa [coordinate, first, second, mixedTensor_tmul, TensorProduct.map_tmul] using
      congrArg coordinate h
  exact zero_ne_one hwitness

/-- The tensor generators expected from specializing the three integral
projector numerators. -/
def specializedGenerators : Fin 3 → (k × k) ⊗[k] (k × k) :=
  let u : k × k := (1, 0)
  let v : k × k := (0, 1)
  ![u ⊗ₜ[k] u, v ⊗ₜ[k] v, (u + v) ⊗ₜ[k] (u + v)]

/-- The three expected specialized tensors span a three-dimensional subspace. -/
theorem specializedGeneratorSpan_finrank :
    Module.finrank k (Submodule.span k (Set.range (specializedGenerators k))) = 3 := by
  have hIndependent : LinearIndependent k (specializedGenerators k) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let first := LinearMap.fst k k k
    let second := LinearMap.snd k k k
    let coordinate (l r : (k × k) →ₗ[k] k) :=
      (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map l r
    have h₂ : c 2 = 0 := by
      simpa [coordinate, first, second, specializedGenerators, Fin.sum_univ_three,
        TensorProduct.map_tmul] using congrArg (coordinate first second) hc
    have h₀ : c 0 = 0 := by
      simpa [coordinate, first, specializedGenerators, Fin.sum_univ_three,
        TensorProduct.map_tmul, h₂] using congrArg (coordinate first first) hc
    have h₁ : c 1 = 0 := by
      simpa [coordinate, second, specializedGenerators, Fin.sum_univ_three,
        TensorProduct.map_tmul, h₂] using congrArg (coordinate second second) hc
    fin_cases i <;> assumption
  simpa using finrank_span_eq_card hIndependent

end

end HodgeConjecture.RankThreeSquareZero
