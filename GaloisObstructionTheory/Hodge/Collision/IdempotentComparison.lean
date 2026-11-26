module

public import GaloisObstructionTheory.Hodge.Collision.FiniteSeparableDecomposition
public import GaloisObstructionTheory.Jacobian.General.Galois.EvaluationEquivalence

@[expose] public section

/-!
# The diagonal idempotent under Galois evaluation

The unit of the diagonal factor evaluates to the indicator of the
equal-sheet pairs. Evaluation thus intertwines multiplication by these
idempotents as linear maps over the base field.
-/

set_option autoImplicit false

namespace HodgeConjecture

noncomputable section

open Classical CollisionIdeals
open scoped TensorProduct CollisionIdeals

universe u v

variable (K L : Type u) (N : Type v) [Field K] [Field L] [Field N]
  [Algebra K L] [Algebra K N]

local notation "Σ" => (L →ₐ[K] N)

/-- The indicator of equal pairs as an element of the equivariant function algebra. -/
def galoisDiagonalIndicator : galoisEquivariantFunctions K N (Σ × Σ) := by
  refine ⟨fun p => if p.1 = p.2 then 1 else 0, (mem_galoisEquivariantFunctions K N).mpr ?_⟩
  intro g p
  change (if g • p.1 = g • p.2 then 1 else 0) = g (if p.1 = p.2 then 1 else 0)
  have coincide : g • p.1 = g • p.2 ↔ p.1 = p.2 := (MulAction.injective g).eq_iff
  by_cases same : p.1 = p.2 <;> simp [coincide, same]

@[simp]
theorem galoisDiagonalIndicator_apply (p : Σ × Σ) :
    (galoisDiagonalIndicator K L N).val p = if p.1 = p.2 then 1 else 0 :=
  rfl

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- The diagonal evaluation is one. Off the diagonal, a nonzero sheet
difference cancels the evaluation of the diagonal idempotent. -/
theorem collisionPairEvaluation_diagonalIdempotent (i j : Σ) :
    collisionPairEvaluation i j (finiteSeparableDiagonalIdempotent K L) =
      if i = j then 1 else 0 := by
  by_cases same : i = j
  · subst j
    rw [ite_eq_left rfl, collisionPairEvaluation_diagonal]
    simp
  · rw [ite_eq_right same]
    obtain ⟨a, different⟩ := DFunLike.ne_iff.mp same
    have annihilates :
        finiteSeparableDiagonalIdempotent K L * (1 ⊗ₜ[K] a - a ⊗ₜ[K] 1) = 0 := by
      simpa only [smul_eq_mul] using
        (Submodule.mem_annihilator.mp (finiteSeparableDiagonalIdempotent_mem_annihilator K L))
          _ (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal K a)
    have evaluated := congrArg (collisionPairEvaluation i j) annihilates
    simp only [map_mul, map_sub, map_zero, collisionPairEvaluation_tmul, map_one, one_mul,
      mul_one] at evaluated
    exact (mul_eq_zero.mp evaluated).resolve_right (sub_ne_zero.mpr different.symm)

variable [FiniteDimensional K N] [IsGalois K N]

/-- The Galois evaluation isomorphism carries the diagonal idempotent to
the indicator of the diagonal. -/
theorem galoisPairEvaluationEquiv_diagonalIdempotent (ι : Σ) :
    galoisPairEvaluationEquiv K L N ι (finiteSeparableDiagonalIdempotent K L) =
      galoisDiagonalIndicator K L N := by
  apply Subtype.ext
  funext p
  exact collisionPairEvaluation_diagonalIdempotent K L N p.1 p.2

/-- The complementary idempotent evaluates to the complementary indicator. -/
theorem galoisPairEvaluationEquiv_residualIdempotent (ι : Σ) :
    galoisPairEvaluationEquiv K L N ι (1 - finiteSeparableDiagonalIdempotent K L) =
      1 - galoisDiagonalIndicator K L N := by
  rw [map_sub, map_one, galoisPairEvaluationEquiv_diagonalIdempotent]

/-- The idempotent comparison square of `K`-linear multiplication maps. -/
theorem galoisIdempotent_square (ι : Σ) :
    let evaluation := (galoisPairEvaluationEquiv K L N ι).toLinearEquiv.toLinearMap
    evaluation.comp (LinearMap.mulLeft K (finiteSeparableDiagonalIdempotent K L)) =
      (LinearMap.mulLeft K (galoisDiagonalIndicator K L N)).comp evaluation := by
  apply LinearMap.ext
  intro z
  change galoisPairEvaluationEquiv K L N ι (finiteSeparableDiagonalIdempotent K L * z) =
    galoisDiagonalIndicator K L N * galoisPairEvaluationEquiv K L N ι z
  rw [map_mul, galoisPairEvaluationEquiv_diagonalIdempotent]

end

end HodgeConjecture
