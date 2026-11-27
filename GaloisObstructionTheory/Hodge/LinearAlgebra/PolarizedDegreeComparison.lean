module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic

@[expose] public section

/-!
# Testing equality by a positive definite quadratic form

A positive definite quadratic form detects equality by its value on a
difference. A linear realization preserves this test when its target quadratic
form pulls back to a nonzero scalar multiple of the source form.

For the Rosati criterion, take the source to be the real endomorphism algebra
of a polarized abelian variety of dimension `g > 0`. The geometric inputs are
positivity of its normalized degree form and the identity
`B (ρ x) = (2 * g) * Q x`. For the complex Tate realization, `B(T) = Re Tr(T* T)`
on the underlying real operator space, with `T*` the Hermitian adjoint.
-/

set_option autoImplicit false

namespace HodgeConjecture.PolarizedDegreeComparison

universe u v w

variable {R : Type u} [CommRing R] [PartialOrder R]
  {M : Type v} [AddCommGroup M] [Module R M] (Q : QuadraticForm R M) (hQ : Q.PosDef)

include hQ

/-- A difference has quadratic value zero exactly when its two terms agree. -/
theorem sub_eq_zero_iff (u v : M) : Q (u - v) = 0 ↔ u = v :=
  hQ.anisotropic.eq_zero_iff.trans sub_eq_zero

variable [NoZeroDivisors R] {W : Type w} [AddCommGroup W] [Module R W]
  (ρ : M →ₗ[R] W) (B : QuadraticForm R W) {c : R} (hc : c ≠ 0)
  (hpull : ∀ x, B (ρ x) = c * Q x)

include hc hpull

/-- The target form detects equality of source vectors on realized differences. -/
theorem realized_sub_eq_zero_iff (u v : M) : B (ρ u - ρ v) = 0 ↔ u = v := by
  rw [← map_sub, hpull, mul_eq_zero, or_iff_right hc, sub_eq_zero_iff Q hQ]

/-- A linear realization satisfying the quadratic pullback identity is injective. -/
theorem injective_of_quadratic_pullback : Function.Injective ρ := by
  intro u v huv
  apply (realized_sub_eq_zero_iff Q hQ ρ B hc hpull u v).mp
  rw [huv, sub_self, map_zero]

end HodgeConjecture.PolarizedDegreeComparison
