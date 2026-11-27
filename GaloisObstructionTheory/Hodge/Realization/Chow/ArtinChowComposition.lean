module

public import GaloisObstructionTheory.Hodge.LinearAlgebra.InvariantMatrixAlgebra
public import GaloisObstructionTheory.Hodge.Realization.Chow.FiniteEtaleChow
public import Mathlib.CategoryTheory.CommSq

@[expose] public section

/-!
# Multiplication of Artin Chow correspondences

The Chow class map and the three projection squares identify the base
pullback–intersection–pushforward product with matrix multiplication in
the invariant subalgebra.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitChowCorrespondence

open AlgebraicGeometry CategoryTheory CollisionIdeals
open HodgeConjecture.OrbitMatrices HodgeConjecture.SplitPointGeometry
open scoped TensorProduct

noncomputable section

universe u

variable (K N A I : Type u) [Field K] [Field N] [CommRing A]
  [Algebra K N] [Algebra K A] [Fintype I] [DecidableEq I]
  [FiniteDimensional K N] [IsGalois K N] [MulAction (N ≃ₐ[K] N) I]

local notation "Y" => Spec (CommRingCat.of A)
local notation "G" => (N ≃ₐ[K] N)

variable (evaluate : (I × I) → A →ₐ[K] N)
  (equivariant : ∀ (g : N ≃ₐ[K] N) s a, evaluate (g • s) a = g (evaluate s a))
  (split : N ⊗[K] A ≃ₐ[N] ((I × I) → N))
  (split_tmul : ∀ (n : N) (a : A) (s : I × I), split (n ⊗ₜ[K] a) s = n * evaluate s a)

include equivariant

/-- The linear equivalence with invariant matrices, with its codomain
presented as the invariant matrix subalgebra. -/
def baseChowInvariantAlgebraEquiv :
    letI : DiscreteTopology Y := galoisPrimeSpectrum_discreteTopology K N (I × I)
      (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
    ZeroDimensionalChow.Chow Y ℚ ≃ₗ[ℚ] invariantMatrixAlgebra G I :=
  baseChowInvariantMatrixEquiv K N A I evaluate equivariant split split_tmul

@[simp]
theorem baseChowInvariantAlgebraEquiv_coe :
    letI : DiscreteTopology Y := galoisPrimeSpectrum_discreteTopology K N (I × I)
      (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
    ∀ z : ZeroDimensionalChow.Chow Y ℚ,
      (baseChowInvariantAlgebraEquiv K N A I evaluate equivariant split split_tmul z :
        Matrix I I ℚ) =
      matrixAlgEquiv N I (splitOrbitChowPullback K N A I split z) := by
  let : DiscreteTopology Y := galoisPrimeSpectrum_discreteTopology K N (I × I)
    (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
  intro z
  have h := LinearMap.congr_fun
    (baseChowInvariantMatrixEquiv_subtype_comp K N A I evaluate equivariant split split_tmul) z
  change (baseChowInvariantMatrixEquiv K N A I evaluate equivariant split split_tmul z :
    Matrix I I ℚ) = _
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply,
    AlgEquiv.toLinearMap_apply] using h

variable (B : Type u) [CommRing B] [Algebra K B]

variable (p12 p23 p13 : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A))
  [IsFinite p12] [Etale p12] [IsFinite p23] [Etale p23] [IsFinite p13]
  (hp13 : p13 ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) =
    Spec.map (CommRingCat.ofHom (algebraMap K B)))
  (split123 : N ⊗[K] B ≃ₐ[N] ((I × I × I) → N))
  (eval123 : (I × I × I) → B →ₐ[K] N)
  (heq123 : ∀ (g : N ≃ₐ[K] N) t b, eval123 (g • t) b = g (eval123 t b))
  (htmul123 : ∀ (n : N) (b : B) (t : I × I × I), split123 (n ⊗ₜ[K] b) t = n * eval123 t b)
  (h12 : CommSq (mapOfFunction N (fun t : I × I × I ↦ (t.1, t.2.1)))
    (splitScalarExtensionProjection K N B (I × I × I) split123)
    (splitOrbitProjection K N A I split) p12)
  (h23 : CommSq (mapOfFunction N (fun t : I × I × I ↦ (t.2.1, t.2.2)))
    (splitScalarExtensionProjection K N B (I × I × I) split123)
    (splitOrbitProjection K N A I split) p23)
  (h13 : CommSq (mapOfFunction N (fun t : I × I × I ↦ (t.1, t.2.2)))
    (splitScalarExtensionProjection K N B (I × I × I) split123)
    (splitOrbitProjection K N A I split) p13)

include hp13 heq123 htmul123 h12 h23 h13

/-- Scalar extension preserves Chow composition on a compatible base
pair and triple presentation. -/
theorem splitOrbitChowPullback_zeroChowComp :
    letI : DiscreteTopology Y := galoisPrimeSpectrum_discreteTopology K N (I × I)
      (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
    ∀ b a : ZeroDimensionalChow.Chow Y ℚ,
      splitOrbitChowPullback K N A I split (ZeroDimensionalChow.zeroChowComp p12 p23 p13 b a) =
        splitOrbitChowPullback K N A I split b * splitOrbitChowPullback K N A I split a := by
  let : DiscreteTopology Y := galoisPrimeSpectrum_discreteTopology K N (I × I)
    (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
  intro b a
  obtain ⟨b, rfl⟩ := (ZeroDimensionalChow.chowEquivCycles Y ℚ).symm.surjective b
  obtain ⟨a, rfl⟩ := (ZeroDimensionalChow.chowEquivCycles Y ℚ).symm.surjective a
  simp only [ZeroDimensionalChow.chowEquivCycles_symm_apply, ZeroDimensionalChow.zeroChowComp_classMap,
    splitOrbitChowPullback_classMap, splitOrbitProjection, mul_eq_comp]
  exact classMap_zeroCycleComp_splitScalarExtension p12 p23 p13 hp13
    split split split split123 eval123 evaluate heq123 equivariant htmul123 split_tmul
    h12.w h23.w h13.w b a

/-- Base Chow composition corresponds to multiplication in the algebra
of invariant matrices. -/
theorem baseChowInvariantAlgebraEquiv_zeroChowComp :
    letI : DiscreteTopology Y := galoisPrimeSpectrum_discreteTopology K N (I × I)
      (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
    ∀ b a : ZeroDimensionalChow.Chow Y ℚ,
      baseChowInvariantAlgebraEquiv K N A I evaluate equivariant split split_tmul
          (ZeroDimensionalChow.zeroChowComp p12 p23 p13 b a) =
        baseChowInvariantAlgebraEquiv K N A I evaluate equivariant split split_tmul b *
          baseChowInvariantAlgebraEquiv K N A I evaluate equivariant split split_tmul a := by
  let : DiscreteTopology Y := galoisPrimeSpectrum_discreteTopology K N (I × I)
    (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
  intro b a
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, baseChowInvariantAlgebraEquiv_coe, ← map_mul]
  exact congrArg (matrixAlgEquiv N I)
    (splitOrbitChowPullback_zeroChowComp K N A I evaluate equivariant split split_tmul
      B p12 p23 p13 hp13 split123 eval123 heq123 htmul123 h12 h23 h13 b a)

end

end HodgeConjecture.SplitChowCorrespondence
