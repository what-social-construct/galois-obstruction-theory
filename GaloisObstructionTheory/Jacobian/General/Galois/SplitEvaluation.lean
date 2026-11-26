module

public import GaloisObstructionTheory.Jacobian.General.FiberProduct.Evaluation
public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Evaluation over a splitting field

After scalar extension, evaluation at the embeddings identifies the source
field with a product of copies of the splitting field. Evaluation at pairs
gives the analogous decomposition of the collision algebra.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

open scoped TensorProduct

variable {K A N I : Type*} [Field K] [CommRing A] [Field N]
  [Algebra K A] [Algebra K N]

/-- Extend the source evaluation maps to the base-changed algebra. -/
def baseChangeEvaluation (evaluations : I → A →ₐ[K] N) : N ⊗[K] A →ₐ[N] (I → N) :=
  AlgHom.pi fun i => Algebra.TensorProduct.productLeftAlgHom (AlgHom.id N N) (evaluations i)

@[simp]
theorem baseChangeEvaluation_tmul (evaluations : I → A →ₐ[K] N) (n : N) (a : A) (i : I) :
    baseChangeEvaluation evaluations (n ⊗ₜ[K] a) i = n * evaluations i a :=
  rfl

/-- Distinct scalar-valued evaluations form a dual basis when their number
equals the original dimension. -/
def baseChangeEvaluationEquiv [Finite I] [FiniteDimensional K A]
    (evaluations : I → A →ₐ[K] N) (hinj : Function.Injective evaluations)
    (hcard : Nat.card I = Module.finrank K A) : N ⊗[K] A ≃ₐ[N] (I → N) := by
  classical
  letI := Fintype.ofFinite I
  let extended : I → N ⊗[K] A →ₐ[N] N := fun i =>
    Algebra.TensorProduct.productLeftAlgHom (AlgHom.id N N) (evaluations i)
  have hextended : Function.Injective extended := by
    intro i j hij
    apply hinj
    ext a
    have h := AlgHom.congr_fun hij (1 ⊗ₜ[K] a)
    change 1 * evaluations i a = 1 * evaluations j a at h
    simpa using h
  have independent := (linearIndependent_toLinearMap N (N ⊗[K] A) N).comp extended hextended
  have dimension : Fintype.card I = Module.finrank N (Module.Dual N (N ⊗[K] A)) := by
    rw [Fintype.card_eq_nat_card, Subspace.dual_finrank_eq, Module.finrank_baseChange]
    exact hcard
  let basis := basisOfLinearIndependentOfCardEqFinrank' _ independent dimension
  let coordinates := (Module.evalEquiv N (N ⊗[K] A)).trans basis.dualBasis.equivFun
  have comparison : ⇑(baseChangeEvaluation evaluations) = ⇑coordinates := by
    funext z i
    change extended i z = _
    simp [coordinates, basis, extended, Module.Basis.dualBasis_equivFun, Module.Dual.eval_apply]
  refine AlgEquiv.ofBijective (baseChangeEvaluation evaluations) ?_
  rw [comparison]
  exact coordinates.bijective

@[simp]
theorem baseChangeEvaluationEquiv_tmul [Finite I] [FiniteDimensional K A]
    (evaluations : I → A →ₐ[K] N) (hinj : Function.Injective evaluations)
    (hcard : Nat.card I = Module.finrank K A) (n : N) (a : A) (i : I) :
    baseChangeEvaluationEquiv evaluations hinj hcard (n ⊗ₜ[K] a) i = n * evaluations i a :=
  rfl

section Sheets

variable (K L N : Type*) [Field K] [Field L] [Field N] [Algebra K L] [Algebra K N]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- Over a splitting field, a scalar-extended source is the algebra of
functions on its embeddings. -/
def splitSheetEvaluationEquiv
    (hsplit : ∀ a : L, ((minpoly K a).map (algebraMap K N)).Splits) :
    N ⊗[K] L ≃ₐ[N] ((L →ₐ[K] N) → N) :=
  baseChangeEvaluationEquiv id Function.injective_id (AlgHom.natCard_of_splits K L N hsplit)

@[simp]
theorem splitSheetEvaluationEquiv_tmul
    (hsplit : ∀ a : L, ((minpoly K a).map (algebraMap K N)).Splits)
    (n : N) (a : L) (i : L →ₐ[K] N) :
    splitSheetEvaluationEquiv K L N hsplit (n ⊗ₜ[K] a) i = n * i a :=
  rfl

/-- Over a splitting field, the scalar-extended collision algebra is the
algebra of functions on pairs of embeddings. -/
def splitPairEvaluationEquiv
    (hsplit : ∀ a : L, ((minpoly K a).map (algebraMap K N)).Splits) :
    N ⊗[K] (L ⊗[K] L) ≃ₐ[N] (((L →ₐ[K] N) × (L →ₐ[K] N)) → N) := by
  refine baseChangeEvaluationEquiv (fun pair => collisionPairEvaluation pair.1 pair.2) ?_ ?_
  · intro p q h
    apply Prod.ext
    · ext a
      simpa using AlgHom.congr_fun h (a ⊗ₜ[K] (1 : L))
    · ext a
      simpa using AlgHom.congr_fun h ((1 : L) ⊗ₜ[K] a)
  · rw [Nat.card_prod, AlgHom.natCard_of_splits K L N hsplit, Module.finrank_tensorProduct]

@[simp]
theorem splitPairEvaluationEquiv_tmul
    (hsplit : ∀ a : L, ((minpoly K a).map (algebraMap K N)).Splits)
    (n : N) (z : L ⊗[K] L) (pair : (L →ₐ[K] N) × (L →ₐ[K] N)) :
    splitPairEvaluationEquiv K L N hsplit (n ⊗ₜ[K] z) pair =
      n * collisionPairEvaluation pair.1 pair.2 z :=
  rfl

end Sheets

end

end CollisionIdeals
