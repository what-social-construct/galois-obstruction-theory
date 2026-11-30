module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Trace.Defs

@[expose] public section

/-!
# The trace projector of a cubic algebra

On a rank-three free commutative algebra in which the base ring admits
division by three, the normalized trace projects onto the scalar submodule.
The kernel is the ordinary trace-zero submodule. A basis indexed by
`Fin 3` expresses the constant-rank hypothesis on an affine chart.
-/

namespace GaloisObstructionTheory.CaseStudies.CubicTrace

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Invertible (3 : R)]

/-- Take the trace, divide by three, and include the resulting scalar. -/
noncomputable def projector : A →ₗ[R] A :=
  (Algebra.linearMap R A).comp (⅟(3 : R) • Algebra.trace R A)

variable {R A} (b : Module.Basis (Fin 3) R A)

include b

omit [Invertible (3 : R)] in
private theorem trace_scalar (s : R) :
    Algebra.trace R A (algebraMap R A s) = 3 * s := by
  simpa [nsmul_eq_mul] using Algebra.trace_algebraMap_of_basis b s

/-- The normalized trace fixes the scalars and maps every element to a scalar. -/
theorem isProj_scalars :
    LinearMap.IsProj (LinearMap.range (Algebra.linearMap R A)) (projector R A) where
  map_mem a := ⟨⅟(3 : R) * Algebra.trace R A a, rfl⟩
  map_id _ h := by
    obtain ⟨s, rfl⟩ := h
    change algebraMap R A (⅟(3 : R) * Algebra.trace R A (algebraMap R A s)) = algebraMap R A s
    rw [trace_scalar b, invOf_mul_cancel_left]

/-- Averaging twice has the same effect as averaging once. -/
theorem projector_idempotent : IsIdempotentElem (projector R A) :=
  (isProj_scalars b).isIdempotentElem

/-- The image consists exactly of scalars. -/
theorem range_projector :
    LinearMap.range (projector R A) = LinearMap.range (Algebra.linearMap R A) :=
  (isProj_scalars b).range

/-- Normalized trace has the same kernel as ordinary algebra trace. -/
theorem ker_projector : LinearMap.ker (projector R A) = LinearMap.ker (Algebra.trace R A) := by
  ext a
  change projector R A a = 0 ↔ Algebra.trace R A a = 0
  constructor
  · intro h
    have ht := congrArg (Algebra.trace R A) h
    change Algebra.trace R A (algebraMap R A (⅟(3 : R) * Algebra.trace R A a)) = _ at ht
    simpa only [trace_scalar b, mul_invOf_cancel_left, map_zero] using ht
  · intro h
    change algebraMap R A (⅟(3 : R) * Algebra.trace R A a) = 0
    rw [h, mul_zero, map_zero]

/-- Constants and trace-zero elements form complementary submodules of the cubic algebra. -/
theorem isCompl_scalars_ker_trace :
    IsCompl (LinearMap.range (Algebra.linearMap R A)) (LinearMap.ker (Algebra.trace R A)) := by
  rw [← ker_projector b]
  exact (isProj_scalars b).isCompl

end GaloisObstructionTheory.CaseStudies.CubicTrace
