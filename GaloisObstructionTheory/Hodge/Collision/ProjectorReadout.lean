module

public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

/-!
# Equal-output pairs for a linear map

Subtracting the first input from the second gives linear coordinates on
the self-fiber product. For an idempotent readout the difference lies in
the image of the complementary projector.
-/

namespace HodgeConjecture.ProjectorReadout

variable {R V W : Type*} [Semiring R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The submodule of pairs on which a linear map has equal values. -/
def equalPairs (T : V →ₗ[R] W) : Submodule R (V × V) :=
  (T.comp (LinearMap.fst R V V)).eqLocus (T.comp (LinearMap.snd R V V))

/-- A pair with equal outputs is its first input and a direction in the kernel. -/
def equalPairsEquiv (T : V →ₗ[R] W) : equalPairs T ≃ₗ[R] V × T.ker where
  toFun p := (p.val.1, ⟨p.val.2 - p.val.1, by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact p.property.symm⟩)
  invFun q := ⟨(q.1, q.1 + q.2.val), by
    change T q.1 = T (q.1 + q.2.val)
    rw [map_add, LinearMap.mem_ker.mp q.2.property, add_zero]⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change p.val.1 + (p.val.2 - p.val.1) = p.val.2
    rw [add_comm, sub_add_cancel]
  right_inv q := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change q.1 + q.2.val - q.1 = q.2.val
      exact add_sub_cancel_left q.1 q.2.val
  map_add' p q := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact add_sub_add_comm p.val.2 q.val.2 p.val.1 q.val.1
  map_smul' r p := by
    apply Prod.ext
    · rfl
    · exact Subtype.ext (smul_sub r p.val.2 p.val.1).symm

/-- In difference coordinates the diagonal has direction zero. -/
theorem equalPairsEquiv_direction_eq_zero_iff (T : V →ₗ[R] W) (p : equalPairs T) :
    (equalPairsEquiv T p).2 = 0 ↔ p.val.1 = p.val.2 := by
  rw [Subtype.ext_iff]
  change p.val.2 - p.val.1 = 0 ↔ p.val.1 = p.val.2
  rw [sub_eq_zero, eq_comm]

/-- Two inputs have the same projected value precisely when their difference
lies in the image of the complementary projector. -/
theorem projector_eq_iff_sub_mem_complement (P : Module.End R V) (hP : IsIdempotentElem P)
    (x y : V) : P x = P y ↔ y - x ∈ LinearMap.range (1 - P) := by
  rw [← LinearMap.IsIdempotentElem.ker_eq_range_one_sub hP, LinearMap.mem_ker,
    map_sub, sub_eq_zero, eq_comm]

end HodgeConjecture.ProjectorReadout
