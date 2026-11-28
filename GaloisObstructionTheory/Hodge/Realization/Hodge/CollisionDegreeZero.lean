module

public import GaloisObstructionTheory.Hodge.Realization.Hodge.AffineDegreeZero
public import GaloisObstructionTheory.Hodge.Realization.Hodge.EmptySymbol
public import GaloisObstructionTheory.Hodge.Collision.SupportedDiagonalFunctions
public import Mathlib.RingTheory.Etale.Field

@[expose] public section

/-!
# The degree-zero Hodge realization of the finite separable collision

The affine Hodge realization evaluates a relative class as a function in
the kernel of restriction to the residual. Its supported unit forgets to
the diagonal idempotent. On a field-valued pair the resulting absolute
class has scalar one for equal sheets and zero for unequal sheets. These
values characterize the normalized class.
-/

set_option autoImplicit false

namespace HodgeConjecture.HodgeDiagonal.CollisionDegreeZero

noncomputable section

open AffineDegreeZero Classical

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [Algebra.IsSeparable K L]

local notation "C" => CollisionAlgebra K L
local notation "ρ" => Ideal.Quotient.mkₐ K (collisionOffDiagonalIdeal K L)
local notation "eΔ" => finiteSeparableDiagonalIdempotent K L

/-- The collision algebra, with its base-field structure, is formally unramified. -/
theorem formallyUnramified : Algebra.FormallyUnramified K C := by
  change Algebra.FormallyUnramified K (TensorProduct K L L)
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  exact Algebra.FormallyUnramified.comp K L _

attribute [local instance] formallyUnramified

/-- Evaluation of an absolute degree-zero Hodge class at the universal point. -/
def absoluteEquiv : classes K C ≃+ C := affineEquiv

/-- Evaluation of a class with support on the diagonal. -/
def supportedEquiv : supported ρ ≃+ (ρ).toAddMonoidHom.ker :=
  AffineDegreeZero.supportedEquiv (q := ρ)

/-- The support-forgetting square commutes on every supported class. -/
theorem forget_square (δ : supported ρ) :
    absoluteEquiv K L δ.1 = (supportedEquiv K L δ).1 :=
  (AffineDegreeZero.supportedEquiv_val (q := ρ) δ).symm

/-- The square as an equality of additive homomorphisms. -/
theorem forget_square_hom :
    (absoluteEquiv K L).toAddMonoidHom.comp (supported ρ).subtype =
      (ρ).toAddMonoidHom.ker.subtype.comp (supportedEquiv K L).toAddMonoidHom := by
  apply AddMonoidHom.ext
  exact forget_square K L

variable [FiniteDimensional K L]

/-- The class obtained by extending the scalar one on the diagonal by zero. -/
def diagonalClass : supported ρ :=
  (supportedEquiv K L).symm ⟨eΔ, congrArg Prod.snd
    (finiteSeparableCollisionProductEquiv_diagonalIdempotent K L)⟩

/-- Forgetting support takes the distinguished class to the marked idempotent. -/
theorem forget_diagonalClass :
    absoluteEquiv K L (diagonalClass K L).1 = eΔ := by
  rw [forget_square, diagonalClass, AddEquiv.apply_symm_apply]

/-- The exterior coefficient of the supported unit on an arbitrary square-zero
test is the scalar image of the value of the diagonal selector at its reduction. -/
theorem diagonalClass_on_test (P : Test K) (p : C →ₐ[K] P.thickening) :
    (diagonalClass K L).1.val P p = algebraMap P.base P.coefficient (p eΔ).fst := by
  rw [evaluate_eq]
  change algebraMap P.base _ (p (absoluteEquiv K L (diagonalClass K L).1)).fst = _
  rw [forget_diagonalClass]

/-- The complementary absolute Hodge class is the unit on the residual. -/
def residualClass : classes K C := (absoluteEquiv K L).symm (1 - eΔ)

@[simp]
theorem residualClass_apply : absoluteEquiv K L (residualClass K L) = 1 - eΔ :=
  (absoluteEquiv K L).apply_symm_apply _

/-- The two absolute classes add to the class of the constant function one. -/
theorem diagonalClass_add_residualClass :
    (diagonalClass K L).1 + residualClass K L = (absoluteEquiv K L).symm 1 := by
  apply (absoluteEquiv K L).injective
  rw [map_add, forget_diagonalClass, residualClass_apply, AddEquiv.apply_symm_apply]
  exact (add_comm _ _).trans (sub_add_cancel _ _)

/-- A class of diagonal support is the distinguished class exactly when it has
scalar one on every diagonal field-valued sheet. -/
theorem eq_diagonalClass_iff (δ : supported ρ) :
    δ = diagonalClass K L ↔ ∀ (F : Type u) [Field F] [Algebra K F] (i : L →ₐ[K] F),
      CollisionIdeals.collisionPairEvaluation i i (absoluteEquiv K L δ.1) = 1 := by
  constructor
  · rintro rfl F _ _ i
    rw [forget_diagonalClass, collisionPairEvaluation_diagonalIdempotent, ite_eq_left rfl]
  · intro h
    apply Subtype.ext
    apply (absoluteEquiv K L).injective
    rw [forget_diagonalClass]
    apply SupportedDiagonalFunctions.eq_diagonalIdempotent_of_restrictions K L
    · have hΔ := h L (AlgHom.id K L)
      rw [CollisionIdeals.collisionPairEvaluation_diagonal] at hΔ
      exact hΔ
    · rw [forget_square]
      exact (supportedEquiv K L δ).2

/-- There is a unique supported class with scalar one on each diagonal sheet. -/
theorem existsUnique_normalized :
    ∃! δ : supported ρ, ∀ (F : Type u) [Field F] [Algebra K F] (i : L →ₐ[K] F),
      CollisionIdeals.collisionPairEvaluation i i (absoluteEquiv K L δ.1) = 1 :=
  ⟨diagonalClass K L, (eq_diagonalClass_iff K L _).mp rfl,
    fun δ h ↦ (eq_diagonalClass_iff K L δ).mpr h⟩

/-- The distinguished class takes the scalar of the empty symbol at an equal
pair and zero at an unequal pair. -/
theorem diagonalClass_fieldPair (F : Type u) [Field F] [Algebra K F] (i j : L →ₐ[K] F) :
    CollisionIdeals.collisionPairEvaluation i j (absoluteEquiv K L (diagonalClass K L).1) =
      if i = j then (1 : F) else 0 := by
  rw [forget_diagonalClass, collisionPairEvaluation_diagonalIdempotent]

/-- With exterior coefficients, the equal-sheet value is the actual determinant
and exterior product of the empty coordinate list. -/
theorem diagonalClass_fieldPair_emptySymbol (F : Type u) [Field F] [Algebra K F]
    (i j : L →ₐ[K] F) (m : ℕ) (A : Matrix (Fin 0) (Fin 0) F) (v : Fin 0 → Fin m → F) :
    let P : Test K := ⟨CommAlgCat.of K F, m⟩
    let p := (TrivSqZeroExt.inlAlgHom K F (Fin m → F)).comp
      (CollisionIdeals.collisionPairEvaluation i j)
    (diagonalClass K L).1.val P p =
      if i = j then A.det • (exteriorPower.ιMulti F 0 v : ExteriorAlgebra F (Fin m → F)) else 0 := by
  dsimp only
  rw [diagonalClass_on_test]
  change algebraMap F _ (CollisionIdeals.collisionPairEvaluation i j eΔ) = _
  rw [collisionPairEvaluation_diagonalIdempotent, emptySymbol_coefficient]
  split <;> simp

/-- The complement has scalar zero on equal sheets and one on unequal sheets. -/
theorem residualClass_fieldPair (F : Type u) [Field F] [Algebra K F] (i j : L →ₐ[K] F) :
    CollisionIdeals.collisionPairEvaluation i j (absoluteEquiv K L (residualClass K L)) =
      if i = j then (0 : F) else 1 := by
  rw [residualClass_apply, map_sub, map_one, collisionPairEvaluation_diagonalIdempotent]
  split <;> simp

end

end HodgeConjecture.HodgeDiagonal.CollisionDegreeZero
