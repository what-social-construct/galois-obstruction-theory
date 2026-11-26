module

public import GaloisObstructionTheory.Jacobian.General.FiberProduct.Evaluation
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Group.Action.Prod

@[expose] public section

/-!
# The Galois evaluation square

Galois automorphisms act on embeddings by postcomposition. Evaluation on
sheets and on pairs takes values in the algebras of equivariant functions.
Restricting the pair evaluation along the diagonal gives evaluation after
tensor multiplication.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

open scoped TensorProduct

section Functions

variable (K N : Type*) [Field K] [Field N] [Algebra K N]

/-- The algebra of equivariant functions to the field with its usual
automorphism action. -/
def galoisEquivariantFunctions (S : Type*) [MulAction (N ≃ₐ[K] N) S] :
    Subalgebra K (S → N) :=
  ⨅ g : N ≃ₐ[K] N,
    (AlgHom.pi fun s : S => Pi.evalAlgHom K (fun _ : S => N) (g • s)).equalizer
      (g.toAlgHom.compLeft S)

theorem mem_galoisEquivariantFunctions {S : Type*} [MulAction (N ≃ₐ[K] N) S]
    {v : S → N} :
    v ∈ galoisEquivariantFunctions K N S ↔ ∀ (g : N ≃ₐ[K] N) (s : S), v (g • s) = g (v s) := by
  simp only [galoisEquivariantFunctions, Algebra.mem_iInf, AlgHom.mem_equalizer,
    funext_iff, AlgHom.pi_apply, Pi.evalAlgHom_apply, AlgHom.compLeft_apply,
    Function.comp_apply, AlgEquiv.coe_toAlgHom]

variable {K N} {A S : Type*} [CommRing A] [Algebra K A] [MulAction (N ≃ₐ[K] N) S]

/-- An equivariant family of evaluations assembles to an algebra map into
the algebra of equivariant functions. -/
def galoisEquivariantEvaluation (evaluate : S → A →ₐ[K] N)
    (equivariant : ∀ (g : N ≃ₐ[K] N) s a, evaluate (g • s) a = g (evaluate s a)) :
    A →ₐ[K] galoisEquivariantFunctions K N S :=
  (AlgHom.pi evaluate).codRestrict _ fun a =>
    (mem_galoisEquivariantFunctions K N).mpr fun g s => equivariant g s a

end Functions

section Sheets

variable (K L N : Type*) [Field K] [Field L] [Field N] [Algebra K L] [Algebra K N]

/-- Galois automorphisms act on embeddings of `L` by postcomposition. -/
scoped instance galoisEmbeddingMulAction : MulAction (N ≃ₐ[K] N) (L →ₐ[K] N) where
  smul g i := g.toAlgHom.comp i
  one_smul i := by ext x; rfl
  mul_smul g h i := by ext x; rfl

local notation "Σ" => (L →ₐ[K] N)

/-- Evaluate a field element in each sheet. -/
def galoisSheetEvaluation : L →ₐ[K] galoisEquivariantFunctions K N Σ :=
  galoisEquivariantEvaluation (fun i : Σ => i) fun _ _ _ => rfl

/-- Evaluate each factor of the self-tensor product in its indicated sheet. -/
def galoisPairEvaluation : L ⊗[K] L →ₐ[K] galoisEquivariantFunctions K N (Σ × Σ) :=
  galoisEquivariantEvaluation (fun p : Σ × Σ => collisionPairEvaluation p.1 p.2) fun g p z =>
    AlgHom.congr_fun (collisionPairEvaluation_postcomp g.toAlgHom p.1 p.2) z

/-- Restrict equivariant functions on pairs to the equal-sheet pairs. -/
def galoisDiagonalRestriction :
    galoisEquivariantFunctions K N (Σ × Σ) →ₐ[K] galoisEquivariantFunctions K N Σ :=
  let restrict := AlgHom.pi fun i : Σ => Pi.evalAlgHom K (fun _ : Σ × Σ => N) (i, i)
  (restrict.comp (galoisEquivariantFunctions K N (Σ × Σ)).val).codRestrict _ fun v =>
    (mem_galoisEquivariantFunctions K N).mpr fun g i =>
      (mem_galoisEquivariantFunctions K N).mp v.property g (i, i)

/-- The square of evaluation and diagonal restriction commutes. -/
theorem galoisEvaluation_diagonal_square :
    (galoisDiagonalRestriction K L N).comp (galoisPairEvaluation K L N) =
      (galoisSheetEvaluation K L N).comp (Algebra.TensorProduct.lmul' K) := by
  apply AlgHom.ext
  intro z
  apply Subtype.ext
  funext i
  exact AlgHom.congr_fun (collisionPairEvaluation_diagonal i) z

end Sheets

end

end CollisionIdeals
