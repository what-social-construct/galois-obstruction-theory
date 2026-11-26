module

public import GaloisObstructionTheory.Jacobian.General.Galois.EquivariantEvaluation
public import GaloisObstructionTheory.Jacobian.General.Galois.SplitEvaluation
public import GaloisObstructionTheory.Jacobian.General.Galois.TensorInvariants
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

/-!
# Evaluation isomorphisms by Galois descent

Over the splitting field, evaluation gives all functions on the sheets or
pairs. Equivariance of a function is exactly the invariance of its preimage
under the automorphisms acting on the scalar factor. Descending that preimage
gives the two isomorphisms in the Galois evaluation square.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

open scoped TensorProduct CollisionIdeals

section Descent

variable {K N A S : Type*} [Field K] [Field N] [Algebra K N]
  [FiniteDimensional K N] [IsGalois K N] [CommRing A] [Algebra K A]
  [MulAction (N ≃ₐ[K] N) S]

/-- A split evaluation equivalence descends to equivariant functions. -/
def galoisEquivariantEvaluationEquiv (evaluate : S → A →ₐ[K] N)
    (equivariant : ∀ (g : N ≃ₐ[K] N) s a, evaluate (g • s) a = g (evaluate s a))
    (split : N ⊗[K] A ≃ₐ[N] (S → N))
    (split_tmul : ∀ (n : N) (a : A) (s : S), split (n ⊗ₜ[K] a) s = n * evaluate s a) :
    A ≃ₐ[K] galoisEquivariantFunctions K N S := by
  let evaluation := galoisEquivariantEvaluation evaluate equivariant
  have evaluation_on_include (a : A) :
      split (Algebra.TensorProduct.includeRight a) = (evaluation a).val := by
    funext s
    change split ((1 : N) ⊗ₜ[K] a) s = evaluate s a
    rw [split_tmul, one_mul]
  have evaluation_on_automorphism (g : N ≃ₐ[K] N) (z : N ⊗[K] A) (s : S) :
      split (Algebra.TensorProduct.map g.toAlgHom (AlgHom.id K A) z) (g • s) = g (split z s) := by
    induction z using TensorProduct.inductionOn with
    | tmul n a => simp [split_tmul, equivariant]
    | add z w hz hw => simp [hz, hw]
  refine AlgEquiv.ofBijective evaluation ⟨?_, ?_⟩
  · intro a b h
    apply Algebra.TensorProduct.includeRight_injective (RingHom.injective (algebraMap K N))
    apply split.injective
    rw [evaluation_on_include, evaluation_on_include, h]
  · intro v
    let z := split.symm (v : S → N)
    have hz : split z = (v : S → N) := split.apply_symm_apply _
    have fixed : ∀ g : N ≃ₐ[K] N, Algebra.TensorProduct.map g.toAlgHom (AlgHom.id K A) z = z := by
      intro g
      apply split.injective
      funext s
      obtain ⟨t, rfl⟩ := MulAction.surjective g s
      rw [evaluation_on_automorphism, hz]
      exact ((mem_galoisEquivariantFunctions K N).mp v.property g t).symm
    obtain ⟨a, ha⟩ := (mem_range_includeRight_iff_fixed z).mpr fixed
    refine ⟨a, Subtype.ext ?_⟩
    rw [← evaluation_on_include, ha, hz]

end Descent

section Sheets

variable (K L N : Type*) [Field K] [Field L] [Field N] [Algebra K L] [Algebra K N]

local notation "Σ" => (L →ₐ[K] N)

/-- A normal target containing the source splits its minimal polynomials. -/
theorem minpoly_splits_of_normal_target [Normal K N] (ι : Σ) (a : L) :
    ((minpoly K a).map (algebraMap K N)).Splits := by
  rw [← minpoly.algHom_eq ι ι.injective a]
  exact (inferInstance : Normal K N).splits (ι a)

variable [FiniteDimensional K L] [Algebra.IsSeparable K L] [FiniteDimensional K N] [IsGalois K N]

/-- The lower horizontal isomorphism of the Galois evaluation square. The
given embedding exhibits `N` as a splitting field for the relevant minimal
polynomials. -/
def galoisSheetEvaluationEquiv (ι : Σ) : L ≃ₐ[K] galoisEquivariantFunctions K N Σ :=
  galoisEquivariantEvaluationEquiv (fun i : Σ => i) (fun _ _ _ => rfl)
    (splitSheetEvaluationEquiv K L N (minpoly_splits_of_normal_target K L N ι))
    (splitSheetEvaluationEquiv_tmul K L N (minpoly_splits_of_normal_target K L N ι))

/-- The upper horizontal isomorphism of the Galois evaluation square. -/
def galoisPairEvaluationEquiv (ι : Σ) :
    L ⊗[K] L ≃ₐ[K] galoisEquivariantFunctions K N (Σ × Σ) :=
  galoisEquivariantEvaluationEquiv (fun p : Σ × Σ => collisionPairEvaluation p.1 p.2)
    (fun g p z => AlgHom.congr_fun (collisionPairEvaluation_postcomp g.toAlgHom p.1 p.2) z)
    (splitPairEvaluationEquiv K L N (minpoly_splits_of_normal_target K L N ι))
    (splitPairEvaluationEquiv_tmul K L N (minpoly_splits_of_normal_target K L N ι))

/-- The evaluation square with both horizontal maps realized as algebra
isomorphisms. -/
theorem galoisEvaluationEquiv_diagonal_square (ι : Σ) :
    (galoisDiagonalRestriction K L N).comp (galoisPairEvaluationEquiv K L N ι).toAlgHom =
      (galoisSheetEvaluationEquiv K L N ι).toAlgHom.comp (Algebra.TensorProduct.lmul' K) :=
  galoisEvaluation_diagonal_square K L N

end Sheets

end

end CollisionIdeals
