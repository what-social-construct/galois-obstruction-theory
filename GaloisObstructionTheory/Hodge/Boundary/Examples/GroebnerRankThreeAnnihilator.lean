module

public import GaloisObstructionTheory.Hodge.Boundary.Examples.GroebnerRankThreeFamily
public import GaloisObstructionTheory.Hodge.Collision.Algebra
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.Tactic.FinCases

public section

/-!
# The diagonal annihilator in the rank-three Gröbner family

Pair evaluation embeds the collision algebra into a product indexed by
pairs of sections. An annihilator element vanishes at every unequal pair
because a scaled sheet indicator separates the two sections. In particular,
every such element is fixed by exchange of the two tensor factors.
-/

set_option autoImplicit false

namespace HodgeConjecture.GroebnerRankThree

open scoped TensorProduct

noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R] {t : R} (ht : t ≠ 0)

private def evaluation : PresentedFamily t →ₐ[R] (Fin 3 → R) :=
  (family t).val.comp (presentationEquiv ht).toAlgHom

private theorem evaluation_injective : Function.Injective (evaluation ht) :=
  Subtype.val_injective.comp (presentationEquiv ht).injective

private def pairEvaluation : CollisionAlgebra R (PresentedFamily t) →ₐ[R] (Fin 3 → Fin 3 → R) :=
  (Algebra.TensorProduct.piScalarRight R R (Fin 3 → R) (Fin 3)).toAlgHom.comp
    (Algebra.TensorProduct.map (evaluation ht) (evaluation ht))

private theorem pairEvaluation_tmul (a b : PresentedFamily t) (i j : Fin 3) :
    pairEvaluation ht (a ⊗ₜ[R] b) i j = evaluation ht a j * evaluation ht b i := by
  simp [pairEvaluation, smul_eq_mul, mul_comm]

private theorem pairEvaluation_injective : Function.Injective (pairEvaluation ht) := by
  let : Module.Free R (PresentedFamily t) :=
    Module.Free.of_basis ((basis ht).map (presentationEquiv ht).symm.toLinearEquiv)
  apply (Algebra.TensorProduct.piScalarRight R R (Fin 3 → R) (Fin 3)).injective.comp
  change Function.Injective (TensorProduct.map (evaluation ht).toLinearMap
    (evaluation ht).toLinearMap)
  exact TensorProduct.map_injective_of_flat_flat _ _ (evaluation_injective ht)
    (evaluation_injective ht)

private def scaledSheet (i : Fin 3) : PresentedFamily t :=
  (presentationEquiv ht).symm (![w₀ t, u t, v t] i)

private theorem evaluation_scaledSheet (i j : Fin 3) :
    evaluation ht (scaledSheet ht i) j = if j = i then t else 0 := by
  change (((presentationEquiv ht) ((presentationEquiv ht).symm (![w₀ t, u t, v t] i)) :
    family t) : Fin 3 → R) j = _
  rw [AlgEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;>
    simp [w₀, u, v, Pi.algebraMap_def, Matrix.vecHead, Matrix.vecTail]

private theorem pairEvaluation_eq_zero_of_ne (z : CollisionAlgebra R (PresentedFamily t))
    (hz : z ∈ collisionOffDiagonalIdeal R (PresentedFamily t)) {i j : Fin 3} (hij : i ≠ j) :
    pairEvaluation ht z i j = 0 := by
  let x := scaledSheet ht j
  let d : CollisionAlgebra R (PresentedFamily t) := x ⊗ₜ[R] 1 - 1 ⊗ₜ[R] x
  have hd : d ∈ collisionObstructionIdeal R (PresentedFamily t) := by
    change collisionMultiplication R (PresentedFamily t) (x ⊗ₜ[R] 1 - 1 ⊗ₜ[R] x) = 0
    simp
  have he : pairEvaluation ht d i j = t := by
    simp [d, x, pairEvaluation_tmul, evaluation_scaledSheet, hij]
  rw [collisionOffDiagonalIdeal_eq_annihilator, Submodule.mem_annihilator] at hz
  have h := congrArg (fun a ↦ pairEvaluation ht a i j) (hz d hd)
  simp only [smul_eq_mul, map_mul, Pi.mul_apply, he, map_zero, Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_right ht

private theorem pairEvaluation_swap (z : CollisionAlgebra R (PresentedFamily t))
    (i j : Fin 3) :
    pairEvaluation ht (Algebra.TensorProduct.comm R (PresentedFamily t) (PresentedFamily t) z)
      i j = pairEvaluation ht z j i := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp [pairEvaluation_tmul, mul_comm]
  | add a b ha hb => simp [ha, hb]

/-- The integral diagonal annihilator is fixed pointwise by tensor-factor exchange. -/
theorem annihilator_swap (ht : t ≠ 0) (z : CollisionAlgebra R (PresentedFamily t))
    (hz : z ∈ collisionOffDiagonalIdeal R (PresentedFamily t)) :
    Algebra.TensorProduct.comm R (PresentedFamily t) (PresentedFamily t) z = z := by
  apply pairEvaluation_injective ht
  funext i j
  rw [pairEvaluation_swap]
  by_cases hij : i = j
  · rw [hij]
  · rw [pairEvaluation_eq_zero_of_ne ht z hz hij,
      pairEvaluation_eq_zero_of_ne ht z hz (Ne.symm hij)]

end

end HodgeConjecture.GroebnerRankThree
