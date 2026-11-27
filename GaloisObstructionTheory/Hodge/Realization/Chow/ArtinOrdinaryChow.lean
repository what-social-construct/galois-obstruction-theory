module

public import GaloisObstructionTheory.Hodge.Realization.Chow.ArtinChowProjector
public import GaloisObstructionTheory.Hodge.Realization.Chow.Examples.SplitOrdinaryChow

@[expose] public section

/-!
# The geometric collision projectors in ordinary split Chow groups

Pull back a base class along the scalar-extension projection using ordinary
finite flat pullback. The ordinary-to-labelled comparison identifies this
map with Artin pullback. In particular, the ordinary images of the two
geometric partial diagonals have the equal- and unequal-pair matrices.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitChowCorrespondence

open AlgebraicGeometry CollisionIdeals SplitPointGeometry
open scoped TensorProduct

noncomputable section

universe u

section Pullback

variable (K N A I : Type u) [Field K] [Field N] [CommRing A] [Algebra K N] [Algebra K A]
  [Fintype I] [FiniteDimensional K N] [Algebra.IsSeparable K N]
  [DiscreteTopology (Spec (CommRingCat.of A))]
  (split : N ⊗[K] A ≃ₐ[N] ((I × I) → N))

/-- Pull a base class into the ordinary degree-zero Chow group of the split pair scheme. -/
def ordinarySplitChowPullback :
    ZeroDimensionalChow.Chow (Spec (CommRingCat.of A)) ℚ →ₗ[ℚ]
      OrdinaryZeroChow.Chow (scheme N (I × I)) :=
  (OrdinaryZeroChow.flatPullback (splitOrbitProjection K N A I split)).comp
    (OrdinaryZeroChow.toZeroDimensionalChow _).symm.toLinearMap

/-- The ordinary and labelled scalar-extension maps agree on every base class. -/
theorem ordinaryChowEquiv_ordinarySplitChowPullback [DecidableEq I]
    (z : ZeroDimensionalChow.Chow (Spec (CommRingCat.of A)) ℚ) :
    SplitZeroCycles.ordinaryChowEquiv N (I × I) (ordinarySplitChowPullback K N A I split z) =
      splitOrbitChowPullback K N A I split z := by
  simpa only [ordinarySplitChowPullback, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using ordinaryChowEquiv_splitOrbitProjection K N A I split
      ((OrdinaryZeroChow.toZeroDimensionalChow _).symm z)

end Pullback

/-- Matrix coordinates of an ordinary rational zero-cycle class on a split pair scheme. -/
def ordinaryChowMatrix (N I : Type u) [Field N] [Fintype I] [DecidableEq I] :
    OrdinaryZeroChow.Chow (scheme N (I × I)) ≃ₗ[ℚ] Matrix I I ℚ :=
  (SplitZeroCycles.ordinaryChowEquiv N (I × I)).trans (matrixAlgEquiv N I).toLinearEquiv

variable (K L N I : Type u) [Field K] [Field L] [Field N] [Algebra K L] [Algebra K N]
  [Fintype I] [DecidableEq I] [FiniteDimensional K N] [IsGalois K N] [MulAction (N ≃ₐ[K] N) I]
  (evaluate : I → L →ₐ[K] N)
  (equivariant : ∀ (g : N ≃ₐ[K] N) i b, evaluate (g • i) b = g (evaluate i b))
  (splitSheets : N ⊗[K] L ≃ₐ[N] (I → N))
  (splitSheets_tmul : ∀ (n : N) (b : L) (s : I), splitSheets (n ⊗ₜ[K] b) s = n * evaluate s b)
  (splitCollision : N ⊗[K] (CollisionAlgebra K L) ≃ₐ[N] ((I × I) → N))
  (splitCollision_tmul : ∀ (n : N) (b : CollisionAlgebra K L) (s : I × I),
    splitCollision (n ⊗ₜ[K] b) s = n * evaluationOnPairs evaluate s b)
  (splitPair : N ⊗[K] (CollisionAlgebra K (CollisionAlgebra K L)) ≃ₐ[N] (((I × I) × (I × I)) → N))
  (splitPair_tmul : ∀ (n : N) (b : CollisionAlgebra K (CollisionAlgebra K L))
    (s : (I × I) × (I × I)), splitPair (n ⊗ₜ[K] b) s = n * evaluationOnPairs (evaluationOnPairs evaluate) s b)
  [Finite (Spec (CommRingCat.of L))]
  [DiscreteTopology (Spec (CommRingCat.of (CollisionAlgebra K (CollisionAlgebra K L))))]

include equivariant splitSheets splitSheets_tmul splitCollision splitCollision_tmul splitPair_tmul

/-- The ordinary Chow matrix of the distinguished geometric component selects the equal pairs. -/
theorem ordinaryChowMatrix_affinePartialDiagonal :
    ordinaryChowMatrix N (I × I)
      (ordinarySplitChowPullback K N _ (I × I) splitPair (affinePartialDiagonalChowClass K L)) =
      Matrix.diagonal (fun s : I × I ↦ if s.1 = s.2 then 1 else 0) := by
  change matrixAlgEquiv N (I × I) (SplitZeroCycles.ordinaryChowEquiv N _
    (ordinarySplitChowPullback K N _ (I × I) splitPair (affinePartialDiagonalChowClass K L))) = _
  rw [ordinaryChowEquiv_ordinarySplitChowPullback]
  exact matrix_splitOrbitChowPullback_affinePartialDiagonalChowClass K L N I evaluate
    equivariant splitSheets splitSheets_tmul splitCollision splitCollision_tmul splitPair splitPair_tmul

/-- The ordinary Chow matrix of the residual geometric component selects the unequal pairs. -/
theorem ordinaryChowMatrix_affineResidualDiagonal
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Finite (Spec (CommRingCat.of (CollisionAlgebra K L)))] :
    ordinaryChowMatrix N (I × I)
      (ordinarySplitChowPullback K N _ (I × I) splitPair (affineResidualDiagonalChowClass K L)) =
      1 - Matrix.diagonal (fun s : I × I ↦ if s.1 = s.2 then 1 else 0) := by
  change matrixAlgEquiv N (I × I) (SplitZeroCycles.ordinaryChowEquiv N _
    (ordinarySplitChowPullback K N _ (I × I) splitPair (affineResidualDiagonalChowClass K L))) = _
  rw [ordinaryChowEquiv_ordinarySplitChowPullback]
  have h := baseChowInvariantAlgebraEquiv_affineResidualDiagonalChowClass K L N I evaluate
    equivariant splitSheets splitSheets_tmul splitCollision splitCollision_tmul splitPair splitPair_tmul
  rwa [baseChowInvariantAlgebraEquiv_coe] at h

end

end HodgeConjecture.SplitChowCorrespondence
