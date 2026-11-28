module

public import GaloisObstructionTheory.Hodge.Collision.SupportedDiagonalFunctions
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Nilpotent.Lemmas

@[expose] public section

/-!
# Residual points over a test algebra

A pair over a commutative algebra factors through the residual clopen precisely
when the two sheets are distinct after every field specialization. The target
may be disconnected or nonreduced. The proof detects the image of the diagonal
idempotent in the residue fields of the target.
-/

namespace HodgeConjecture

open CollisionIdeals

noncomputable section

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable {B : Type u} [CommRing B] [Algebra K B]

local notation "C" => CollisionAlgebra K L
local notation "eΔ" => finiteSeparableDiagonalIdempotent K L
local notation "I" => collisionOffDiagonalIdeal K L

/-- The diagonal selector vanishes on a pair exactly when every field
specialization consists of unequal sheets. -/
theorem pairEvaluation_zero_iff_fieldwise_ne (i j : L →ₐ[K] B) :
    collisionPairEvaluation i j eΔ = 0 ↔
      ∀ (F : Type u) [Field F] [Algebra K F] (f : B →ₐ[K] F), f.comp i ≠ f.comp j := by
  classical
  have eval (F : Type u) [Field F] [Algebra K F] (f : B →ₐ[K] F) :
      f (collisionPairEvaluation i j eΔ) = if f.comp i = f.comp j then 1 else 0 := by
    change (f.comp (collisionPairEvaluation i j)) eΔ = _
    rw [← collisionPairEvaluation_postcomp, collisionPairEvaluation_diagonalIdempotent]
  constructor
  · intro h F _ _ f hij
    have he := eval F f
    simp [h, hij] at he
  · intro h
    apply ((finiteSeparableDiagonalIdempotent_isIdempotent K L).map
      (collisionPairEvaluation i j)).eq_zero_of_isNilpotent
    apply nilpotent_iff_mem_prime.mpr
    intro P hP
    let f := IsScalarTower.toAlgHom K B P.ResidueField
    apply Ideal.algebraMap_residueField_eq_zero.mp
    exact (eval P.ResidueField f).trans (ite_eq_right (h P.ResidueField f))

/-- A test point kills the diagonal selector exactly when its algebra map
descends to the residual quotient. -/
theorem residual_factor_iff (p : C →ₐ[K] B) :
    (∃ g : (C ⧸ I) →ₐ[K] B, g.comp (Ideal.Quotient.mkₐ K I) = p) ↔ p eΔ = 0 := by
  have he : Ideal.Quotient.mkₐ K I eΔ = 0 :=
    congrArg Prod.snd (finiteSeparableCollisionProductEquiv_diagonalIdempotent K L)
  constructor
  · rintro ⟨g, rfl⟩
    change g (Ideal.Quotient.mkₐ K I eΔ) = 0
    rw [he, map_zero]
  · intro hp
    refine ⟨Ideal.Quotient.liftₐ I p (fun x hx ↦ ?_), rfl⟩
    have hx' : Ideal.Quotient.mkₐ L I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hprod : eΔ * x = x := by
      apply (finiteSeparableCollisionProductEquiv K L).injective
      rw [map_mul, finiteSeparableCollisionProductEquiv_diagonalIdempotent]
      apply Prod.ext
      · exact one_mul _
      · exact (zero_mul _).trans hx'.symm
    rw [← hprod, map_mul, hp, zero_mul]

end

end HodgeConjecture
