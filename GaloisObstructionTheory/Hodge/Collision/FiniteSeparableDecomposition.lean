module

public import GaloisObstructionTheory.Hodge.Collision.AffineGeometry
public import Mathlib.RingTheory.Unramified.Field

@[expose] public section

/-!
# The canonical algebraic split for a finite separable extension

The collision algebra splits by tensor multiplication and the quotient by
the annihilator of its diagonal ideal. The algebra structure is through
the left tensor factor.
-/

set_option autoImplicit false

namespace HodgeConjecture

noncomputable section

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- The intrinsic product map is the pair of the diagonal multiplication
and the quotient map to the residual algebra. -/
def finiteSeparableCollisionProductEquiv :
    CollisionAlgebra K L ≃ₐ[L] L × (CollisionAlgebra K L ⧸ collisionOffDiagonalIdeal K L) := by
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  have defects := affineCollisionDefects_vanish_of_formallyUnramified K L
  let crt := (collisionProductDecomposition K L defects.1 defects.2).trans
    (RingEquiv.prodCongr (collisionDiagonalQuotientEquiv K L) (RingEquiv.refl _))
  let productMap := (Algebra.TensorProduct.lmul'' K : CollisionAlgebra K L →ₐ[L] L).prod
    (Ideal.Quotient.mkₐ L (collisionOffDiagonalIdeal K L))
  refine AlgEquiv.ofBijective productMap ?_
  have comparison : ⇑productMap = ⇑crt := by
    funext x
    apply Prod.ext
    · exact (collisionDiagonalQuotientEquiv_mk K L x).symm
    · rfl
  rw [comparison]
  exact crt.bijective

/-- The first projection in the algebraic square is multiplication. -/
@[simp]
theorem fst_finiteSeparableCollisionProductEquiv :
    (AlgHom.fst L L (CollisionAlgebra K L ⧸ collisionOffDiagonalIdeal K L)).comp
      (finiteSeparableCollisionProductEquiv K L).toAlgHom = Algebra.TensorProduct.lmul'' K :=
  rfl

/-- The second projection in the algebraic square is the residual quotient. -/
@[simp]
theorem snd_finiteSeparableCollisionProductEquiv :
    (AlgHom.snd L L (CollisionAlgebra K L ⧸ collisionOffDiagonalIdeal K L)).comp
      (finiteSeparableCollisionProductEquiv K L).toAlgHom =
        Ideal.Quotient.mkₐ L (collisionOffDiagonalIdeal K L) :=
  rfl

/-- The unit of the diagonal factor of the intrinsic collision product. -/
def finiteSeparableDiagonalIdempotent : CollisionAlgebra K L :=
  (finiteSeparableCollisionProductEquiv K L).symm (1, 0)

@[simp]
theorem finiteSeparableCollisionProductEquiv_diagonalIdempotent :
    finiteSeparableCollisionProductEquiv K L (finiteSeparableDiagonalIdempotent K L) = (1, 0) :=
  (finiteSeparableCollisionProductEquiv K L).apply_symm_apply _

theorem finiteSeparableDiagonalIdempotent_isIdempotent :
    IsIdempotentElem (finiteSeparableDiagonalIdempotent K L) := by
  show finiteSeparableDiagonalIdempotent K L * finiteSeparableDiagonalIdempotent K L =
    finiteSeparableDiagonalIdempotent K L
  apply (finiteSeparableCollisionProductEquiv K L).injective
  rw [map_mul, finiteSeparableCollisionProductEquiv_diagonalIdempotent]
  simp

@[simp]
theorem finiteSeparableDiagonalIdempotent_multiplication :
    Algebra.TensorProduct.lmul' K (finiteSeparableDiagonalIdempotent K L) = 1 :=
  congrArg Prod.fst (finiteSeparableCollisionProductEquiv_diagonalIdempotent K L)

theorem finiteSeparableDiagonalIdempotent_mem_annihilator :
    finiteSeparableDiagonalIdempotent K L ∈ (collisionObstructionIdeal K L).annihilator := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact congrArg Prod.snd (finiteSeparableCollisionProductEquiv_diagonalIdempotent K L)

end

end HodgeConjecture
