module

public import GaloisObstructionTheory.Hodge.Cycles.ZeroDimensionalChow
public import GaloisObstructionTheory.Hodge.Realization.Chow.Examples.SplitOrbitPullback
public import GaloisObstructionTheory.Hodge.Realization.Chow.FiniteEtaleComposition

@[expose] public section

/-!
# Chow classes on finite étale schemes

The zero-dimensional quotient carries the cycle composition law and the
pullback to split Chow classes. The orbit classification supplies the
discrete topology of the base required for the quotient construction.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CollisionIdeals SchemeCycles
open scoped TensorProduct

noncomputable section

universe u

namespace ZeroDimensionalChow

/-- Composition on the zero-dimensional quotients of the pair schemes. -/
def zeroChowComp {X12 X23 X13 U : Scheme.{u}}
    [DiscreteTopology X12] [DiscreteTopology X23] [DiscreteTopology X13]
    (p12 : U ⟶ X12) (p23 : U ⟶ X23) (p13 : U ⟶ X13)
    [IsFinite p12] [IsFinite p23] [IsFinite p13]
    (b : Chow X23 ℚ) (a : Chow X12 ℚ) : Chow X13 ℚ :=
  classMap X13 ℚ (zeroCycleComp p12 p23 p13 (chowEquivCycles X23 ℚ b) (chowEquivCycles X12 ℚ a))

@[simp]
theorem zeroChowComp_classMap {X12 X23 X13 U : Scheme.{u}}
    [DiscreteTopology X12] [DiscreteTopology X23] [DiscreteTopology X13]
    (p12 : U ⟶ X12) (p23 : U ⟶ X23) (p13 : U ⟶ X13)
    [IsFinite p12] [IsFinite p23] [IsFinite p13]
    (b : Cycles X23 ℚ) (a : Cycles X12 ℚ) :
    zeroChowComp p12 p23 p13 (classMap X23 ℚ b) (classMap X12 ℚ a) =
      classMap X13 ℚ (zeroCycleComp p12 p23 p13 b a) := by
  simp only [zeroChowComp, chowEquivCycles_classMap]

end ZeroDimensionalChow

namespace SplitChowCorrespondence

open OrbitMatrices

variable (K N A I : Type u) [Field K] [Field N] [CommRing A]
  [Algebra K N] [Algebra K A] [Fintype I] [FiniteDimensional K N]

local notation "Y" => Spec (CommRingCat.of A)
local notation "G" => (N ≃ₐ[K] N)

/-- Pullback of base cycles followed by the split Chow class map descends
through the base Chow quotient. -/
def splitOrbitChowPullback [DiscreteTopology Y] [DecidableEq I]
    (split : N ⊗[K] A ≃ₐ[N] ((I × I) → N)) :
    ZeroDimensionalChow.Chow Y ℚ →ₗ[ℚ] EndAlgebra N I :=
  (ZeroDimensionalChow.relations Y ℚ).liftQ
    ((SplitZeroCycles.classMap N (I × I) ℚ).comp
      (finiteFiberPullback (splitOrbitProjection K N A I split) ℚ))
    (by rw [ZeroDimensionalChow.relations_eq_bot]; exact bot_le)

@[simp]
theorem splitOrbitChowPullback_classMap [DiscreteTopology Y] [DecidableEq I]
    (split : N ⊗[K] A ≃ₐ[N] ((I × I) → N)) (z : Cycles Y ℚ) :
    splitOrbitChowPullback K N A I split (ZeroDimensionalChow.classMap Y ℚ z) =
      SplitZeroCycles.classMap N (I × I) ℚ
        (finiteFiberPullback (splitOrbitProjection K N A I split) ℚ z) := rfl

variable [IsGalois K N] [MulAction (N ≃ₐ[K] N) I]
variable (evaluate : (I × I) → A →ₐ[K] N)
  (equivariant : ∀ (g : N ≃ₐ[K] N) s a, evaluate (g • s) a = g (evaluate s a))
  (split : N ⊗[K] A ≃ₐ[N] ((I × I) → N))
  (split_tmul : ∀ (n : N) (a : A) (s : I × I), split (n ⊗ₜ[K] a) s = n * evaluate s a)

include equivariant

/-- Rational Chow classes on the descended pair scheme correspond to
invariant matrices. The chosen equivariant evaluation supplies the
discrete topology of that scheme. -/
def baseChowInvariantMatrixEquiv :
    letI : DiscreteTopology Y := galoisPrimeSpectrum_discreteTopology K N (I × I)
      (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
    ZeroDimensionalChow.Chow Y ℚ ≃ₗ[ℚ] InvariantMatrices G I := by
  let : DiscreteTopology Y := galoisPrimeSpectrum_discreteTopology K N (I × I)
    (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
  exact (ZeroDimensionalChow.chowEquivCycles Y ℚ).trans
    (baseCycleInvariantMatrixEquiv K N A I evaluate equivariant split split_tmul)

@[simp]
theorem baseChowInvariantMatrixEquiv_classMap (z : Cycles Y ℚ) :
    letI : DiscreteTopology Y := galoisPrimeSpectrum_discreteTopology K N (I × I)
      (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
    baseChowInvariantMatrixEquiv K N A I evaluate equivariant split split_tmul
        (ZeroDimensionalChow.classMap Y ℚ z) =
      baseCycleInvariantMatrixEquiv K N A I evaluate equivariant split split_tmul z := by
  simp only [baseChowInvariantMatrixEquiv, LinearEquiv.trans_apply,
    ZeroDimensionalChow.chowEquivCycles_classMap]

variable [DecidableEq I]

/-- The Chow equivalence is realized by the descended pullback and the
actual matrix coordinates on split Chow correspondences. -/
theorem baseChowInvariantMatrixEquiv_subtype_comp :
    letI : DiscreteTopology Y := galoisPrimeSpectrum_discreteTopology K N (I × I)
      (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
    (InvariantMatrices G I).subtype.comp
        (baseChowInvariantMatrixEquiv K N A I evaluate equivariant split split_tmul).toLinearMap =
      (matrixAlgEquiv N I).toLinearMap.comp (splitOrbitChowPullback K N A I split) := by
  let : DiscreteTopology Y := galoisPrimeSpectrum_discreteTopology K N (I × I)
    (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
  apply LinearMap.ext
  intro z
  obtain ⟨c, rfl⟩ := (ZeroDimensionalChow.chowEquivCycles Y ℚ).symm.surjective z
  rw [ZeroDimensionalChow.chowEquivCycles_symm_apply]
  have h := LinearMap.congr_fun
    (baseCycleInvariantMatrixEquiv_subtype_comp K N A I evaluate equivariant split split_tmul) c
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearMap_apply,
    baseChowInvariantMatrixEquiv_classMap,
    splitOrbitChowPullback_classMap, splitOrbitPullbackMatrix_apply] using h

end SplitChowCorrespondence

end

end HodgeConjecture
