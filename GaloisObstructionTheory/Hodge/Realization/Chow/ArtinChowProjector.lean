module

public import GaloisObstructionTheory.Hodge.Collision.AffineResidualInclusion
public import GaloisObstructionTheory.Hodge.Cycles.ClopenFundamentalCycle
public import GaloisObstructionTheory.Hodge.Realization.Chow.ArtinChowDiagonal
public import GaloisObstructionTheory.Hodge.Realization.Chow.Examples.SplitChowDiagonal

@[expose] public section

/-!
# The geometric partial diagonal in the Artin Chow comparison

The distinguished inclusion of `Spec L` into the collision scheme sends
a split sheet `s` to `(s,s)`. Pushing its fundamental cycle through
that inclusion and then through the full relative diagonal gives the
Chow projector onto the equal-pair labels. The same pushforward from
the residual component gives the complementary Chow projector.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitChowCorrespondence

open AlgebraicGeometry CollisionIdeals SchemeCycles
open HodgeConjecture.SplitPointGeometry
open scoped TensorProduct

noncomputable section

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- Push the fundamental cycle along the distinguished diagonal inclusion
and then along the full relative diagonal of the collision scheme. -/
def affinePartialDiagonalChowClass [Finite (Spec (CommRingCat.of L))]
    [DiscreteTopology (Spec (CommRingCat.of (CollisionAlgebra K (CollisionAlgebra K L))))] :
    ZeroDimensionalChow.Chow (Spec (CommRingCat.of (CollisionAlgebra K (CollisionAlgebra K L)))) ℚ :=
  ZeroDimensionalChow.classMap (Spec (CommRingCat.of (CollisionAlgebra K (CollisionAlgebra K L)))) ℚ
    (finitePushforward (affineDiagonalToTensor K (CollisionAlgebra K L)) ℚ
      (finitePushforward (affineDiagonalToTensor K L) ℚ (fundamentalZeroCycle (Spec (CommRingCat.of L)) ℚ)))

section Residual

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [Finite (Spec (CommRingCat.of (CollisionAlgebra K L)))]
  [DiscreteTopology (Spec (CommRingCat.of (CollisionAlgebra K (CollisionAlgebra K L))))]

/-- Push the residual component's fundamental cycle along its clopen
inclusion and then along the relative diagonal of the collision scheme. -/
def affineResidualDiagonalChowClass :
    ZeroDimensionalChow.Chow (Spec (CommRingCat.of (CollisionAlgebra K (CollisionAlgebra K L)))) ℚ := by
  let : Finite (finiteSeparableCollisionEtaleDecomposition K L).offDiagonal :=
    affineCollisionSpecResidual_finite K L
  exact ZeroDimensionalChow.classMap _ ℚ
    (finitePushforward (affineDiagonalToTensor K (CollisionAlgebra K L)) ℚ
      (finitePushforward (affineCollisionSpecResidualInclusion K L) ℚ (fundamentalZeroCycle _ ℚ)))

/-- The two clopen inclusions partition the fundamental cycle before
diagonal pushforward. Their Chow correspondences therefore add to the unit. -/
theorem affineResidualDiagonalChowClass_eq_sub [Finite (Spec (CommRingCat.of L))] :
    affineResidualDiagonalChowClass K L =
      affineDiagonalChowClass K (CollisionAlgebra K L) - affinePartialDiagonalChowClass K L := by
  let : Finite (finiteSeparableCollisionEtaleDecomposition K L).offDiagonal :=
    affineCollisionSpecResidual_finite K L
  have hj : affineDiagonalToTensor K L = affineCollisionSpecDiagonalInclusion K L :=
    affineDiagonalToTensor_eq K L
  let : IsOpenImmersion (affineDiagonalToTensor K L) := by rw [hj]; infer_instance
  have hRanges : IsCompl (Set.range (affineDiagonalToTensor K L))
      (Set.range (affineCollisionSpecResidualInclusion K L)) := by
    rw [hj]
    exact affineCollisionSpecRanges_isCompl K L
  have h := finitePushforward_fundamentalZeroCycle_add_of_isCompl (affineDiagonalToTensor K L)
    (affineCollisionSpecResidualInclusion K L) ℚ hRanges
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  unfold affinePartialDiagonalChowClass affineResidualDiagonalChowClass affineDiagonalChowClass
  rw [← map_add, ← map_add, h]

/-- An empty residual component contributes the zero correspondence. -/
theorem affineResidualDiagonalChowClass_eq_zero_of_isEmpty
    [IsEmpty (finiteSeparableCollisionEtaleDecomposition K L).offDiagonal] :
    affineResidualDiagonalChowClass K L = 0 := by
  simp only [affineResidualDiagonalChowClass, fundamentalZeroCycle_eq_zero_of_isEmpty, map_zero]

end Residual

variable (N I : Type u) [Field N] [Algebra K N] [Fintype I] [DecidableEq I]
  [FiniteDimensional K N] [IsGalois K N] [MulAction (N ≃ₐ[K] N) I]

variable (evaluate : I → L →ₐ[K] N)
  (equivariant : ∀ (g : N ≃ₐ[K] N) i b, evaluate (g • i) b = g (evaluate i b))
  (splitSheets : N ⊗[K] L ≃ₐ[N] (I → N))
  (splitSheets_tmul : ∀ (n : N) (b : L) (s : I), splitSheets (n ⊗ₜ[K] b) s = n * evaluate s b)
  (splitCollision : N ⊗[K] (CollisionAlgebra K L) ≃ₐ[N] ((I × I) → N))
  (splitCollision_tmul : ∀ (n : N) (b : CollisionAlgebra K L) (s : I × I),
    splitCollision (n ⊗ₜ[K] b) s = n * evaluationOnPairs evaluate s b)
  (splitPair : N ⊗[K] (CollisionAlgebra K (CollisionAlgebra K L)) ≃ₐ[N] (((I × I) × (I × I)) → N))
  (splitPair_tmul : ∀ (n : N) (b : CollisionAlgebra K (CollisionAlgebra K L))
    (s : (I × I) × (I × I)),
    splitPair (n ⊗ₜ[K] b) s = n * evaluationOnPairs (evaluationOnPairs evaluate) s b)

variable [Finite (Spec (CommRingCat.of L))]
  [DiscreteTopology (Spec (CommRingCat.of (CollisionAlgebra K (CollisionAlgebra K L))))]

include equivariant splitSheets splitSheets_tmul splitCollision splitCollision_tmul splitPair splitPair_tmul

/-- The partial diagonal correspondence has matrix equal to the
diagonal indicator of the equal-pair locus. -/
theorem matrix_splitOrbitChowPullback_affinePartialDiagonalChowClass :
    matrixAlgEquiv N (I × I)
      (splitOrbitChowPullback K N (CollisionAlgebra K (CollisionAlgebra K L)) (I × I) splitPair
        (affinePartialDiagonalChowClass K L)) =
      Matrix.diagonal (fun s : I × I ↦ if s.1 = s.2 then 1 else 0) := by
  let : DiscreteTopology (Spec (CommRingCat.of (CollisionAlgebra K L))) :=
    galoisPrimeSpectrum_discreteTopology K N (I × I)
      (galoisEquivariantEvaluationEquiv (evaluationOnPairs evaluate)
        (evaluationOnPairs_equivariant evaluate equivariant) splitCollision splitCollision_tmul)
  let z := finitePushforward (affineDiagonalToTensor K L) ℚ (fundamentalZeroCycle (Spec (CommRingCat.of L)) ℚ)
  let zN := finiteFiberPullback (splitOrbitProjection K N (CollisionAlgebra K L) I splitCollision) ℚ z
  let weight : I × I → ℚ := fun s ↦ if s.1 = s.2 then 1 else 0
  have hInner := splitOrbitChowPullback_affineDiagonalChowClass K N L I evaluate
    splitSheets splitSheets_tmul splitCollision splitCollision_tmul equivariant
  change splitOrbitChowPullback K N (CollisionAlgebra K L) I splitCollision
    (ZeroDimensionalChow.classMap (Spec (CommRingCat.of (CollisionAlgebra K L))) ℚ z) = 1 at hInner
  rw [splitOrbitChowPullback_classMap] at hInner
  have hMatrix := congrArg (matrixAlgEquiv N I) hInner
  change matrixAlgEquiv N I (SplitZeroCycles.classMap N (I × I) ℚ zN) = _ at hMatrix
  rw [map_one] at hMatrix
  have hCycle : zN = SplitChowDiagonal.cyclesOfFunction N (I × I) weight := by
    apply (SplitZeroCycles.coordinates N (I × I) ℚ).injective
    funext ⟨i, j⟩
    rw [SplitChowDiagonal.coordinates_cyclesOfFunction]
    have hCoeff := congrArg (fun M : Matrix I I ℚ ↦ M j i) hMatrix
    simpa only [matrixAlgEquiv_apply, matrixCoordinates_apply, SplitZeroCycles.chowCoordinates_classMap,
      Matrix.one_apply, weight, @eq_comm I j i] using hCoeff
  have hOuter := finiteFiberPullback_affineDiagonalToTensor K N (CollisionAlgebra K L) (I × I)
    (evaluationOnPairs evaluate) splitCollision splitCollision_tmul splitPair splitPair_tmul
    (evaluationOnPairs_equivariant evaluate equivariant) z
  change finiteFiberPullback
      (splitOrbitProjection K N (CollisionAlgebra K (CollisionAlgebra K L)) (I × I) splitPair) ℚ
      (finitePushforward (affineDiagonalToTensor K (CollisionAlgebra K L)) ℚ z) =
    SplitZeroCycles.pushforward N ℚ (fun s : I × I ↦ (s, s)) zN at hOuter
  rw [affinePartialDiagonalChowClass,
    splitOrbitChowPullback_classMap, hOuter, hCycle, ← SplitZeroCycles.chowPushforward_classMap]
  exact SplitChowDiagonal.matrix_diagonalLinear N (I × I) weight

/-- The Artin comparison carries the actual partial diagonal to the
same diagonal matrix of equal-pair coefficients. -/
theorem baseChowInvariantAlgebraEquiv_affinePartialDiagonalChowClass :
    (baseChowInvariantAlgebraEquiv K N (CollisionAlgebra K (CollisionAlgebra K L)) (I × I)
      (evaluationOnPairs (evaluationOnPairs evaluate))
      (evaluationOnPairs_equivariant (evaluationOnPairs evaluate)
        (evaluationOnPairs_equivariant evaluate equivariant)) splitPair splitPair_tmul
      (affinePartialDiagonalChowClass K L) : Matrix (I × I) (I × I) ℚ) =
      Matrix.diagonal (fun s : I × I ↦ if s.1 = s.2 then 1 else 0) := by
  rw [baseChowInvariantAlgebraEquiv_coe]
  exact matrix_splitOrbitChowPullback_affinePartialDiagonalChowClass K L N I evaluate
    equivariant splitSheets splitSheets_tmul splitCollision splitCollision_tmul splitPair splitPair_tmul

variable [Finite (Spec (CommRingCat.of (CollisionAlgebra K L)))]

/-- The complementary class maps to the complementary matrix projector. -/
theorem baseChowInvariantAlgebraEquiv_complementPartialDiagonal :
    (baseChowInvariantAlgebraEquiv K N (CollisionAlgebra K (CollisionAlgebra K L)) (I × I)
      (evaluationOnPairs (evaluationOnPairs evaluate))
      (evaluationOnPairs_equivariant (evaluationOnPairs evaluate)
        (evaluationOnPairs_equivariant evaluate equivariant)) splitPair splitPair_tmul
      (affineDiagonalChowClass K (CollisionAlgebra K L) - affinePartialDiagonalChowClass K L) :
        Matrix (I × I) (I × I) ℚ) =
      1 - Matrix.diagonal (fun s : I × I ↦ if s.1 = s.2 then 1 else 0) := by
  have hFull := baseChowInvariantAlgebraEquiv_affineDiagonalChowClass K N (CollisionAlgebra K L) (I × I)
    (evaluationOnPairs evaluate) splitCollision splitCollision_tmul splitPair splitPair_tmul
    (evaluationOnPairs_equivariant evaluate equivariant)
  have hPartial := baseChowInvariantAlgebraEquiv_affinePartialDiagonalChowClass K L N I evaluate
    equivariant splitSheets splitSheets_tmul splitCollision splitCollision_tmul splitPair splitPair_tmul
  rw [map_sub, Subalgebra.coe_sub, hFull, Subalgebra.coe_one, hPartial]

/-- The correspondence pushed from the residual component acts by the
complement of the equal-pair projector. -/
theorem baseChowInvariantAlgebraEquiv_affineResidualDiagonalChowClass
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    (baseChowInvariantAlgebraEquiv K N (CollisionAlgebra K (CollisionAlgebra K L)) (I × I)
      (evaluationOnPairs (evaluationOnPairs evaluate))
      (evaluationOnPairs_equivariant (evaluationOnPairs evaluate)
        (evaluationOnPairs_equivariant evaluate equivariant)) splitPair splitPair_tmul
      (affineResidualDiagonalChowClass K L) : Matrix (I × I) (I × I) ℚ) =
      1 - Matrix.diagonal (fun s : I × I ↦ if s.1 = s.2 then 1 else 0) := by
  rw [affineResidualDiagonalChowClass_eq_sub]
  exact baseChowInvariantAlgebraEquiv_complementPartialDiagonal K L N I evaluate
    equivariant splitSheets splitSheets_tmul splitCollision splitCollision_tmul splitPair splitPair_tmul

end

end HodgeConjecture.SplitChowCorrespondence
