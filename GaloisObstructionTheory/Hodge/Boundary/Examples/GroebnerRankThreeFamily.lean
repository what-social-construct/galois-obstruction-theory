module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

public section

/-!
# Evaluation model for the rank-three Gröbner family

The three points `(0, 0)`, `(t, 0)`, and `(0, t)` give a subalgebra of
triples. Over a domain with `t ≠ 0`, the coordinates of each triple in
the basis `1, u, v` are unique. The three scaled sheet indicators are
pairwise orthogonal and each squares to `t` times itself.
-/

set_option autoImplicit false

namespace HodgeConjecture.GroebnerRankThree

variable {R : Type*} [CommRing R]

/-- Triples of the form `(a, a + t * b, a + t * c)`. -/
@[expose] def family (t : R) : Subalgebra R (Fin 3 → R) where
  carrier := {x | ∃ b c : R, x 1 = x 0 + t * b ∧ x 2 = x 0 + t * c}
  add_mem' := by
    rintro x y ⟨b, c, hx₁, hx₂⟩ ⟨d, e, hy₁, hy₂⟩
    refine ⟨b + d, c + e, ?_, ?_⟩
    · change x 1 + y 1 = (x 0 + y 0) + t * (b + d)
      rw [hx₁, hy₁]
      ring
    · change x 2 + y 2 = (x 0 + y 0) + t * (c + e)
      rw [hx₂, hy₂]
      ring
  mul_mem' := by
    rintro x y ⟨b, c, hx₁, hx₂⟩ ⟨d, e, hy₁, hy₂⟩
    refine ⟨x 0 * d + b * y 0 + t * b * d, x 0 * e + c * y 0 + t * c * e, ?_, ?_⟩
    · change x 1 * y 1 = x 0 * y 0 + t * (x 0 * d + b * y 0 + t * b * d)
      rw [hx₁, hy₁]
      ring
    · change x 2 * y 2 = x 0 * y 0 + t * (x 0 * e + c * y 0 + t * c * e)
      rw [hx₂, hy₂]
      ring
  algebraMap_mem' a := ⟨0, 0, by change a = a + t * 0; simp,
    by change a = a + t * 0; simp⟩

/-- Evaluation of `a + bu + cv` at the three sections. -/
@[expose] def coordinateMap (t : R) : (Fin 3 → R) →ₗ[R] family t where
  toFun x := ⟨![x 0, x 0 + t * x 1, x 0 + t * x 2], x 1, x 2, rfl, rfl⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' a x := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [smul_eq_mul] <;> ring

@[simp]
theorem coordinateMap_apply (t : R) (x : Fin 3 → R) :
    ((coordinateMap t x : family t) : Fin 3 → R) =
      ![x 0, x 0 + t * x 1, x 0 + t * x 2] := rfl

/-- The evaluation coordinates give a free model when `t` is nonzero. -/
theorem coordinateMap_bijective [IsDomain R] {t : R} (ht : t ≠ 0) :
    Function.Bijective (coordinateMap t) := by
  constructor
  · intro x y h
    have h₀ : x 0 = y 0 := congrArg (fun z : family t ↦ z.val 0) h
    have h₁ : x 0 + t * x 1 = y 0 + t * y 1 :=
      congrArg (fun z : family t ↦ z.val 1) h
    have h₂ : x 0 + t * x 2 = y 0 + t * y 2 :=
      congrArg (fun z : family t ↦ z.val 2) h
    rw [h₀] at h₁ h₂
    funext i
    fin_cases i
    · exact h₀
    · exact mul_left_cancel₀ ht (add_left_cancel h₁)
    · exact mul_left_cancel₀ ht (add_left_cancel h₂)
  · rintro ⟨x, b, c, h₁, h₂⟩
    refine ⟨![x 0, b, c], Subtype.ext ?_⟩
    funext i
    fin_cases i
    · rfl
    · exact h₁.symm
    · exact h₂.symm

/-- The basis `1, u, v` obtained from the evaluation coordinates. -/
noncomputable def basis [IsDomain R] {t : R} (ht : t ≠ 0) :
    Module.Basis (Fin 3) R (family t) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective (coordinateMap t)
    (coordinateMap_bijective ht)).symm

/-- The first nonconstant generator, with values `(0, t, 0)`. -/
@[expose] def u (t : R) : family t := coordinateMap t ![0, 1, 0]

/-- The second nonconstant generator, with values `(0, 0, t)`. -/
@[expose] def v (t : R) : family t := coordinateMap t ![0, 0, 1]

@[simp]
theorem basis_zero [IsDomain R] {t : R} (ht : t ≠ 0) : basis ht 0 = 1 := by
  rw [basis, Module.Basis.coe_ofEquivFun]
  apply Subtype.ext
  funext i
  fin_cases i <;> simp

@[simp]
theorem basis_one [IsDomain R] {t : R} (ht : t ≠ 0) : basis ht 1 = u t := by
  rw [basis, Module.Basis.coe_ofEquivFun]
  change coordinateMap t (Pi.single 1 1) = u t
  congr 1
  funext i
  fin_cases i <;> simp

@[simp]
theorem basis_two [IsDomain R] {t : R} (ht : t ≠ 0) : basis ht 2 = v t := by
  rw [basis, Module.Basis.coe_ofEquivFun]
  change coordinateMap t (Pi.single 2 1) = v t
  congr 1
  funext i
  fin_cases i <;> simp

/-- The scaled indicator of the first sheet. -/
@[expose] def w₀ (t : R) : family t := algebraMap R (family t) t - u t - v t

/-- The first Gröbner relation in the evaluation model. -/
theorem u_sq (t : R) : u t ^ 2 = t • u t := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [u, pow_two, smul_eq_mul]

/-- The second Gröbner relation in the evaluation model. -/
theorem u_mul_v (t : R) : u t * v t = 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [u, v]

/-- The third Gröbner relation in the evaluation model. -/
theorem v_sq (t : R) : v t ^ 2 = t • v t := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [v, pow_two, smul_eq_mul]

theorem w₀_sq (t : R) : w₀ t ^ 2 = t • w₀ t := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [w₀, u, v, pow_two, smul_eq_mul, Pi.algebraMap_def,
    Matrix.vecHead, Matrix.vecTail]

theorem w₀_mul_u (t : R) : w₀ t * u t = 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [w₀, u, v, Pi.algebraMap_def, Matrix.vecHead, Matrix.vecTail]

theorem w₀_mul_v (t : R) : w₀ t * v t = 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [w₀, u, v, Pi.algebraMap_def, Matrix.vecHead, Matrix.vecTail]

noncomputable section

open MvPolynomial

local notation "uₚ" => (X (0 : Fin 2) : MvPolynomial (Fin 2) R)
local notation "vₚ" => (X (1 : Fin 2) : MvPolynomial (Fin 2) R)

/-- The ideal of the three weight-homogenized relations. -/
@[expose] def relationIdeal (t : R) : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {uₚ ^ 2 - C t * uₚ, uₚ * vₚ, vₚ ^ 2 - C t * vₚ}

/-- The two-variable presentation over the parameter ring. -/
abbrev PresentedFamily (t : R) := MvPolynomial (Fin 2) R ⧸ relationIdeal t

/-- The quotient map from the two-variable polynomial ring. -/
abbrev presentationMk (t : R) := Ideal.Quotient.mk (relationIdeal t)

local notation "q" => presentationMk

private theorem q_u_sq (t : R) : q t uₚ ^ 2 = q t (C t) * q t uₚ := by
  have h : uₚ ^ 2 - C t * uₚ ∈ relationIdeal t := Ideal.subset_span (by simp)
  simpa only [map_sub, map_pow, map_mul, sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.2 h

private theorem q_u_mul_v (t : R) : q t uₚ * q t vₚ = 0 := by
  have h : uₚ * vₚ ∈ relationIdeal t := Ideal.subset_span (by simp)
  simpa only [map_mul] using Ideal.Quotient.eq_zero_iff_mem.2 h

private theorem q_v_sq (t : R) : q t vₚ ^ 2 = q t (C t) * q t vₚ := by
  have h : vₚ ^ 2 - C t * vₚ ∈ relationIdeal t := Ideal.subset_span (by simp)
  simpa only [map_sub, map_pow, map_mul, sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.2 h

private theorem polynomial_normalForm (t : R) (p : MvPolynomial (Fin 2) R) :
    ∃ a b c : R, q t p = q t (C a) + q t (C b) * q t uₚ + q t (C c) * q t vₚ := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, 0, by simp⟩
  | add p p' hp hp' =>
    obtain ⟨a, b, c, hp⟩ := hp
    obtain ⟨a', b', c', hp'⟩ := hp'
    refine ⟨a + a', b + b', c + c', ?_⟩
    rw [map_add, hp, hp']
    simp only [map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨a, b, c, hp⟩ := hp
    rw [map_mul, hp]
    fin_cases i
    · refine ⟨0, a + t * b, 0, ?_⟩
      change (_ + _ + _) * q t uₚ = _
      calc
        _ = q t (C a) * q t uₚ + q t (C b) * (q t uₚ ^ 2) +
            q t (C c) * (q t uₚ * q t vₚ) := by ring
        _ = _ := by
          rw [q_u_sq, q_u_mul_v]
          simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add, map_add, map_mul]
          ring
    · refine ⟨0, 0, a + t * c, ?_⟩
      change (_ + _ + _) * q t vₚ = _
      calc
        _ = q t (C a) * q t vₚ + q t (C b) * (q t uₚ * q t vₚ) +
            q t (C c) * (q t vₚ ^ 2) := by ring
        _ = _ := by
          rw [q_v_sq, q_u_mul_v]
          simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add, map_add, map_mul]
          ring

/-- Every quotient class has a representative linear in the two generators. -/
theorem presentation_normalForm (t : R) (p : PresentedFamily t) :
    ∃ a b c : R, p = q t (C a) + q t (C b) * q t uₚ + q t (C c) * q t vₚ := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective p
  exact polynomial_normalForm t f

private def polynomialEvaluation (t : R) : MvPolynomial (Fin 2) R →ₐ[R] family t :=
  aeval ![u t, v t]

private theorem relationIdeal_le_ker (t : R) :
    relationIdeal t ≤ RingHom.ker (polynomialEvaluation t).toRingHom := by
  apply Ideal.span_le.mpr
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · simp [polynomialEvaluation, u_sq, Algebra.smul_def]
  · simp [polynomialEvaluation, u_mul_v]
  · simp [polynomialEvaluation, v_sq, Algebra.smul_def]

/-- Evaluation on the three sections factors through the weighted presentation. -/
def presentationEvaluation (t : R) : PresentedFamily t →ₐ[R] family t :=
  Ideal.Quotient.liftₐ _ (polynomialEvaluation t) (fun _ h ↦ relationIdeal_le_ker t h)

private theorem presentationEvaluation_normalForm (t a b c : R) :
    presentationEvaluation t (q t (C a) + q t (C b) * q t uₚ + q t (C c) * q t vₚ) =
      coordinateMap t ![a, b, c] := by
  simp only [map_add, map_mul, presentationEvaluation, Ideal.Quotient.liftₐ_apply,
    Ideal.Quotient.lift_mk, AlgHom.coe_toRingHom, polynomialEvaluation, aeval_C, aeval_X]
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [u, v, Pi.algebraMap_def]
  all_goals ring

/-- The quotient by the three displayed relations is the rank-three evaluation algebra. -/
noncomputable def presentationEquiv [IsDomain R] {t : R} (ht : t ≠ 0) :
    PresentedFamily t ≃ₐ[R] family t := by
  apply AlgEquiv.ofBijective (presentationEvaluation t)
  constructor
  · intro p p' h
    obtain ⟨a, b, c, rfl⟩ := presentation_normalForm t p
    obtain ⟨a', b', c', rfl⟩ := presentation_normalForm t p'
    rw [presentationEvaluation_normalForm, presentationEvaluation_normalForm] at h
    have h := (coordinateMap_bijective ht).injective h
    have ha : a = a' := congrFun h 0
    have hb : b = b' := congrFun h 1
    have hc : c = c' := congrFun h 2
    rw [ha, hb, hc]
  · intro x
    obtain ⟨z, rfl⟩ := (coordinateMap_bijective ht).surjective x
    have hz : ![z 0, z 1, z 2] = z := by
      funext i
      fin_cases i <;> rfl
    refine ⟨q t (C (z 0)) + q t (C (z 1)) * q t uₚ + q t (C (z 2)) * q t vₚ, ?_⟩
    rw [presentationEvaluation_normalForm, hz]

end

end HodgeConjecture.GroebnerRankThree
