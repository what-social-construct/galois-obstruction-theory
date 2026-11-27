module

public import GaloisObstructionTheory.Hodge.Boundary.Examples.SquareCover
public import GaloisObstructionTheory.Hodge.Boundary.DifferentBaseChange

@[expose] public section

/-!
# Tensor presentation of the square-cover collision

Adjoining a square root commutes with scalar extension. Over a ring with
a chosen root `x`, this identifies the base change with the two-branch
coordinate ring. For the self-collision, the chosen root is the first tensor
coordinate and evaluation along the diagonal is the original multiplication.
-/

set_option autoImplicit false

namespace HodgeConjecture.SquareCover

open Polynomial Algebra
open scoped Polynomial TensorProduct

noncomputable section

variable {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]

/-- The square cover over a base with coordinate `t`. -/
def coverPolynomial (t : B) : B[X] := X ^ 2 - C t

abbrev Cover (t : B) := AdjoinRoot (coverPolynomial t)

/-- The square-cover equation with coefficients in the tensor product. -/
def tensorPolynomial (R : Type*) [CommRing R] [Algebra B R] (t : B) :
    (R ⊗[B] B)[X] :=
  (coverPolynomial t).map (Algebra.TensorProduct.includeRight :
    B →ₐ[B] R ⊗[B] B).toRingHom

theorem tensorPolynomial_map (t : B) (x : R) (hx : algebraMap B R t = x ^ 2) :
    (tensorPolynomial R t).map (Algebra.TensorProduct.rid B R R).toRingHom = equation x := by
  rw [tensorPolynomial, Polynomial.map_map, equation_eq, coverPolynomial]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  congr 2
  change (Algebra.TensorProduct.rid B R R) (1 ⊗ₜ[B] t) = x ^ 2
  simpa [Algebra.TensorProduct.rid_tmul, Algebra.smul_def] using hx

/-- The scalar extension of the square cover to a ring with a marked root. -/
def baseChangeEquiv (t : B) (x : R) (hx : algebraMap B R t = x ^ 2) :
    R ⊗[B] Cover t ≃ₐ[R] Collision x :=
  (AdjoinRoot.tensorAlgEquiv (coverPolynomial t) (tensorPolynomial R t) rfl).trans
    (AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid B R R) (tensorPolynomial R t)
      (equation x) (Associated.of_eq (tensorPolynomial_map t x hx)))

@[simp] theorem baseChangeEquiv_second_root (t : B) (x : R) (hx : algebraMap B R t = x ^ 2) :
    baseChangeEquiv t x hx (1 ⊗ₜ[B] AdjoinRoot.root (coverPolynomial t)) =
      AdjoinRoot.root (equation x) := by
  rw [baseChangeEquiv, AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_root,
    AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]

theorem cover_root_sq (t : B) :
    algebraMap B (Cover t) t = AdjoinRoot.root (coverPolynomial t) ^ 2 := by
  have h := AdjoinRoot.eval₂_root (coverPolynomial t)
  change (X ^ 2 - C t).eval₂ (AdjoinRoot.of (coverPolynomial t))
    (AdjoinRoot.root (coverPolynomial t)) = 0 at h
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact (sub_eq_zero.mp h).symm

/-- The actual self-tensor algebra presented on the second root. -/
def tensorCollisionEquiv (t : B) :
    CollisionAlgebra B (Cover t) ≃ₐ[Cover t] Collision (AdjoinRoot.root (coverPolynomial t)) :=
  baseChangeEquiv t _ (cover_root_sq t)

/-- The diagonal evaluation in these coordinates agrees with tensor multiplication. -/
theorem diagonal_eq_tensorMultiplication (t : B) :
    diagonal (AdjoinRoot.root (coverPolynomial t)) =
      (collisionMultiplication B (Cover t)).toRingHom.comp (tensorCollisionEquiv t).symm.toRingHom := by
  let x := AdjoinRoot.root (coverPolynomial t)
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change diagonal x (AdjoinRoot.of (equation x) a) =
      collisionMultiplication B (Cover t) ((tensorCollisionEquiv t).symm (AdjoinRoot.of (equation x) a))
    rw [← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes]
    change _ = collisionMultiplication B (Cover t) (a ⊗ₜ[B] 1)
    simp [diagonal, AdjoinRoot.algebraMap_eq]
  · have hr : (tensorCollisionEquiv t).symm (AdjoinRoot.root (equation x)) = 1 ⊗ₜ[B] x :=
      (tensorCollisionEquiv t).symm_apply_eq.mpr (baseChangeEquiv_second_root t x (cover_root_sq t)).symm
    change diagonal x (AdjoinRoot.root (equation x)) = collisionMultiplication B (Cover t)
      ((tensorCollisionEquiv t).symm (AdjoinRoot.root (equation x)))
    rw [hr]
    simp [diagonal, CollisionFoundations.diagonalMultiplication_tmul]

/-- The collision Noether different of the square cover is the ideal `(2x)`. -/
theorem collisionNoetherDifferent_eq (t : B) :
    collisionNoetherDifferentIdeal B (Cover t) =
      Ideal.span {2 * AdjoinRoot.root (coverPolynomial t)} := by
  let x := AdjoinRoot.root (coverPolynomial t)
  have h := noetherDifferentIdeal_map_eq_of_equiv (tensorCollisionEquiv t).symm.toRingEquiv
    (RingEquiv.refl _) (diagonal x) (collisionMultiplication B (Cover t)).toRingHom
    (by simpa using (diagonal_eq_tensorMultiplication t).symm)
  change noetherDifferentIdeal (collisionMultiplication B (Cover t)).toRingHom = _
  simpa [noetherDifferentIdeal_diagonal] using h.symm

/-- The contact ring of the tensor-product collision is the diagonal modulo `2x`. -/
def tensorContactEquiv (t : B) :
    CollisionContactRing B (Cover t) ≃+* Cover t ⧸ Ideal.span {2 * AdjoinRoot.root (coverPolynomial t)} :=
  (collisionContactRingEquivDifferentQuotient B (Cover t)).trans
    (Ideal.quotEquivOfEq (collisionNoetherDifferent_eq t))

end

end HodgeConjecture.SquareCover
