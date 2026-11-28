import HodgeDiagonal.CollisionPoints
import HodgeDiagonal.NormalizedSymbol
import GaloisObstructionTheory.Hodge.Collision.SupportedDiagonalFunctions

/-!
# The supported Hodge diagonal of a finite separable collision algebra

Evaluate relative and absolute degree-zero classes at the pair of tensor-factor
inclusions. The relative class vanishes on distinct field-valued sheets, so its
evaluation belongs to the kernel of residual restriction. The normalized
diagonal symbol evaluates to one at equal sheets and gives the marked idempotent.
-/

noncomputable section

open CategoryTheory New.Variety
open scoped MonoidalCategory

namespace HodgeConjecture.HodgeDiagonal

set_option backward.isDefEq.respectTransparency false

variable (K L : Type) [Field K] [Field L] [Algebra K L]

local notation "X" => fieldPoints K L
local notation "C" => CollisionAlgebra K L
local notation "Cₖ" => CommAlgCat.of K (CollisionAlgebra K L)

/-- The absolute realization reads a degree-zero Hodge class as a regular function. -/
def collisionAbsoluteEvaluation (ξ : HodgeH (freeAb.obj (X ⊗ X)) 0) : C :=
  evaluate ξ (universalCollisionPair K L)

theorem collisionPairEvaluation_evaluateRelative (δ : HodgeH (relFreeAb (offDiagonal X)) 0)
    {B : CommAlg K} (i j : L →ₐ[K] B) :
    CollisionIdeals.collisionPairEvaluation i j (evaluateRelative δ (universalCollisionPair K L)) =
      evaluateRelative δ (collisionPairPoint K L (B := B) i j) := by
  rw [← map_universalCollisionPair K L (B := B) i j]
  exact (evaluateRelative_natural δ (CommAlgCat.ofHom (CollisionIdeals.collisionPairEvaluation i j))
    (universalCollisionPair K L)).symm

/-- At a pair of distinct field-valued sheets, every supported class evaluates to zero. -/
theorem evaluateRelative_offDiagonal_fieldPair (δ : HodgeH (relFreeAb (offDiagonal X)) 0)
    (N : Type) [Field N] [Algebra K N] (i j : L →ₐ[K] N) (hne : i ≠ j) :
    evaluateRelative δ (collisionPairPoint K L (B := CommAlgCat.of K N) i j) = 0 := by
  letI := fieldPoints_separated K L
  let p (f : L →ₐ[K] N) : (X).obj (CommAlgCat.of K N) := ⟨CommAlgCat.ofHom f⟩
  have hp : p i ≠ p j := fun h ↦ hne (congrArg (fun x : (X).obj (CommAlgCat.of K N) ↦ x.down.hom) h)
  exact evaluateRelative_eq_zero_of_mem δ _ (mem_offDiagonal_of_ne (Field.toIsField N) hp)

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- Evaluation of a supported class takes values in the kernel of residual restriction. -/
def collisionSupportedEvaluation (δ : HodgeH (relFreeAb (offDiagonal X)) 0) :
    SupportedDiagonalFunctions.diagonalSupport K L :=
  ⟨evaluateRelative δ (universalCollisionPair K L), by
    apply SupportedDiagonalFunctions.mem_diagonalSupport_of_offDiagonal_fieldPairs K L
    intro N _ _ i j h
    rw [collisionPairEvaluation_evaluateRelative K L δ (B := CommAlgCat.of K N)]
    exact evaluateRelative_offDiagonal_fieldPair K L δ N i j h⟩

/-- Forgetting supports on the Hodge side gives the inclusion of supported functions
on the collision-algebra side. -/
theorem collision_forget_square (δ : HodgeH (relFreeAb (offDiagonal X)) 0) :
    collisionAbsoluteEvaluation K L (HodgeH.map (relFreeAb.π (offDiagonal X)) δ) =
      (collisionSupportedEvaluation K L δ : C) :=
  evaluate_forget δ (universalCollisionPair K L)

variable [CharZero K]

/-- The chartwise normalization in the upstream diagonal-class existence theorem. -/
def IsNormalizedCollisionSymbol (δ : HodgeH (relFreeAb (offDiagonal X)) 0) : Prop :=
  ∀ (B : CommAlg K) (p : (X).obj B), IsField B.carrier →
    ∃ (a : EtaleChart 0 X) (O : Subfunctor (X ⊗ X)),
      IsOpenSubfunctor O ∧ (p, p) ∈ O.obj B ∧ IsDiagonalSymbolOn δ a O

/-- The normalized Hodge symbol, after forgetting support, evaluates to the marked
diagonal idempotent of the collision algebra. -/
theorem collisionSymbol_forget_eq_diagonalIdempotent (δ : HodgeH (relFreeAb (offDiagonal X)) 0)
    (hδ : IsNormalizedCollisionSymbol K L δ) :
    collisionAbsoluteEvaluation K L (HodgeH.map (relFreeAb.π (offDiagonal X)) δ) =
      finiteSeparableDiagonalIdempotent K L := by
  classical
  rw [collision_forget_square]
  change evaluateRelative δ (universalCollisionPair K L) = _
  apply SupportedDiagonalFunctions.ext_fieldPairs K L
  intro N _ _ i j
  rw [collisionPairEvaluation_evaluateRelative K L δ (B := CommAlgCat.of K N),
    collisionPairEvaluation_diagonalIdempotent]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    let p : (X).obj (CommAlgCat.of K N) := ⟨CommAlgCat.ofHom i⟩
    obtain ⟨a, O, _, hp, hs⟩ := hδ (CommAlgCat.of K N) p (Field.toIsField N)
    exact evaluateRelative_diagonal_eq_one p hp hs
  · rw [if_neg h]
    exact evaluateRelative_offDiagonal_fieldPair K L δ N i j h

/-- On the supported side, the normalized Hodge symbol is extension by zero
of the constant function one on the diagonal. -/
theorem collisionSymbol_supported_eq_diagonalUnit (δ : HodgeH (relFreeAb (offDiagonal X)) 0)
    (hδ : IsNormalizedCollisionSymbol K L δ) :
    collisionSupportedEvaluation K L δ = (SupportedDiagonalFunctions.diagonalEquiv K L).symm 1 := by
  apply Subtype.ext
  exact (collision_forget_square K L δ).symm.trans
    ((collisionSymbol_forget_eq_diagonalIdempotent K L δ hδ).trans
      (SupportedDiagonalFunctions.forget_diagonalUnit K L).symm)

/-- The zero-dimensional atlas produces a normalized supported Hodge class whose
absolute regular function is the collision diagonal idempotent. -/
theorem exists_collisionSymbol :
    ∃ δ : HodgeH (relFreeAb (offDiagonal X)) 0, IsNormalizedCollisionSymbol K L δ ∧
      collisionAbsoluteEvaluation K L (HodgeH.map (relFreeAb.π (offDiagonal X)) δ) =
        finiteSeparableDiagonalIdempotent K L := by
  obtain ⟨δ, hδ⟩ := exists_diagonal_class (fieldPoints_hasAtlas K L)
  exact ⟨δ, hδ, collisionSymbol_forget_eq_diagonalIdempotent K L δ hδ⟩

end HodgeConjecture.HodgeDiagonal
