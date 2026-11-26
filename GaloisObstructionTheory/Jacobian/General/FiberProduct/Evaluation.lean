module

public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

/-!
# Evaluation at a pair of embeddings

Two algebra maps into a commutative target evaluate the two factors of the
self-tensor product. On the diagonal this evaluation factors through
multiplication. Postcomposition transports both evaluations together.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

open scoped TensorProduct

variable {K L N P : Type*}
  [CommSemiring K] [CommSemiring L] [CommSemiring N] [CommSemiring P]
  [Algebra K L] [Algebra K N] [Algebra K P]

/-- Evaluate the left factor by `i` and the right factor by `j`. -/
def collisionPairEvaluation (i j : L →ₐ[K] N) : L ⊗[K] L →ₐ[K] N :=
  Algebra.TensorProduct.productMap i j

@[simp]
theorem collisionPairEvaluation_tmul (i j : L →ₐ[K] N) (a b : L) :
    collisionPairEvaluation i j (a ⊗ₜ[K] b) = i a * j b :=
  rfl

/-- Restriction to the pair `(i, i)` is evaluation after tensor multiplication. -/
theorem collisionPairEvaluation_diagonal (i : L →ₐ[K] N) :
    collisionPairEvaluation i i = i.comp (Algebra.TensorProduct.lmul' K) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  simp

/-- Postcomposition by a Galois automorphism acts on both embeddings of a
pair. The same identity holds for any algebra map of targets. -/
theorem collisionPairEvaluation_postcomp (f : N →ₐ[K] P) (i j : L →ₐ[K] N) :
    collisionPairEvaluation (f.comp i) (f.comp j) = f.comp (collisionPairEvaluation i j) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  simp

end

end CollisionIdeals
