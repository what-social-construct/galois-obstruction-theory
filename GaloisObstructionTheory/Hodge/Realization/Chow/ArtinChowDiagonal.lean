module

public import GaloisObstructionTheory.Hodge.Collision.AffineGeometry
public import GaloisObstructionTheory.Hodge.Cycles.FundamentalZeroCycle
public import GaloisObstructionTheory.Hodge.Realization.Chow.ArtinChowComposition
public import GaloisObstructionTheory.Jacobian.General.FiberProduct.Evaluation

@[expose] public section

/-!
# The geometric diagonal in the Artin Chow comparison

Tensor multiplication presents the actual relative diagonal. Its finite
pushforward sends the fundamental zero-cycle to the diagonal Chow class.
The scalar-extension square identifies this class with the geometric
split diagonal and hence with the identity matrix.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitChowCorrespondence

open AlgebraicGeometry CategoryTheory CollisionIdeals SchemeCycles
open HodgeConjecture.SplitPointGeometry
open scoped BigOperators TensorProduct

noncomputable section

universe u

section Affine

variable (K B : Type u) [Field K] [CommRing B] [Algebra K B]

/-- The relative diagonal in the tensor-product presentation of the pair scheme. -/
def affineDiagonalToTensor :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of (CollisionAlgebra K B)) :=
  Spec.map (CommRingCat.ofHom (collisionMultiplication K B).toRingHom)

theorem affineDiagonalToTensor_eq :
    affineDiagonalToTensor K B =
      affineCollisionDiagonal K B ≫ (affineSelfCollisionSpecIso K B).hom := by
  rw [affineCollisionDiagonal_eq, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

instance : IsClosedImmersion (affineDiagonalToTensor K B) :=
  IsClosedImmersion.spec_of_surjective _ (collisionMultiplication_surjective K B)

theorem affineDiagonalToTensor_toBase :
    affineDiagonalToTensor K B ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (CollisionAlgebra K B))) =
        Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
  rw [affineDiagonalToTensor, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (collisionMultiplication K B).comp_algebraMap

/-- The full diagonal class is the pushforward of the fundamental
zero-cycle along the relative diagonal. -/
def affineDiagonalChowClass [Finite (Spec (CommRingCat.of B))]
    [DiscreteTopology (Spec (CommRingCat.of (CollisionAlgebra K B)))] :
    ZeroDimensionalChow.Chow (Spec (CommRingCat.of (CollisionAlgebra K B))) ℚ :=
  ZeroDimensionalChow.classMap _ ℚ
    (finitePushforward (affineDiagonalToTensor K B) ℚ
      (fundamentalZeroCycle (Spec (CommRingCat.of B)) ℚ))

end Affine

section Evaluation

variable {K N B I : Type u} [Field K] [Field N] [CommRing B]
  [Algebra K N] [Algebra K B]

/-- The evaluations of the two factors give the evaluation at a pair of labels. -/
def evaluationOnPairs (evaluate : I → B →ₐ[K] N) (p : I × I) :
    CollisionAlgebra K B →ₐ[K] N :=
  collisionPairEvaluation (evaluate p.1) (evaluate p.2)

theorem evaluationOnPairs_equivariant [MulAction (N ≃ₐ[K] N) I]
    (evaluate : I → B →ₐ[K] N)
    (he : ∀ (g : N ≃ₐ[K] N) i b, evaluate (g • i) b = g (evaluate i b))
    (g : N ≃ₐ[K] N) (p : I × I) (z : CollisionAlgebra K B) :
    evaluationOnPairs evaluate (g • p) z = g (evaluationOnPairs evaluate p z) := by
  have h (i : I) : evaluate (g • i) = g.toAlgHom.comp (evaluate i) :=
    AlgHom.ext (he g i)
  change collisionPairEvaluation (evaluate (g • p.1)) (evaluate (g • p.2)) z =
    g (collisionPairEvaluation (evaluate p.1) (evaluate p.2) z)
  rw [h p.1, h p.2, collisionPairEvaluation_postcomp]
  rfl

end Evaluation

private theorem split_fundamentalZeroCycle_eq_sum (N I : Type u)
    [Field N] [Fintype I] [Finite (scheme N I)] :
    fundamentalZeroCycle (scheme N I) ℚ = ∑ i, SplitZeroCycles.pointCycle N I ℚ i := by
  symm
  simpa only [SplitZeroCycles.coordinates_apply, fundamentalZeroCycle_apply, one_smul] using
    SplitZeroCycles.sum_pointCycles N ℚ (fundamentalZeroCycle (scheme N I) ℚ)

variable (K N B I : Type u) [Field K] [Field N] [CommRing B]
  [Algebra K N] [Algebra K B]

local notation "Y" => Spec (CommRingCat.of B)
local notation "P" => CollisionAlgebra K B
local notation "Y₂" => Spec (CommRingCat.of (CollisionAlgebra K B))

variable (evaluate : I → B →ₐ[K] N)
  (splitSingle : N ⊗[K] B ≃ₐ[N] (I → N))
  (split_tmul : ∀ (n : N) (b : B) (s : I), splitSingle (n ⊗ₜ[K] b) s = n * evaluate s b)
  (splitPair : N ⊗[K] (CollisionAlgebra K B) ≃ₐ[N] ((I × I) → N))
  (splitPair_tmul : ∀ (n : N) (b : CollisionAlgebra K B) (s : I × I),
    splitPair (n ⊗ₜ[K] b) s = n * evaluationOnPairs evaluate s b)

include split_tmul splitPair_tmul in
/-- The actual affine diagonal becomes the map of split labels `s ↦ (s,s)`. -/
theorem affineDiagonal_splitScalarExtension :
    CommSq (mapOfFunction N (fun s : I ↦ (s, s)))
      (splitScalarExtensionProjection K N B I splitSingle)
      (splitOrbitProjection K N P I splitPair)
      (affineDiagonalToTensor K B) := by
  constructor
  change Spec.map _ ≫
      (Spec.map (CommRingCat.ofHom splitPair.toRingEquiv.toRingHom) ≫ Spec.map _) =
    (Spec.map (CommRingCat.ofHom splitSingle.toRingEquiv.toRingHom) ≫ Spec.map _) ≫ Spec.map _
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  funext s
  change splitPair ((1 : N) ⊗ₜ[K] b) (s, s) =
    splitSingle ((1 : N) ⊗ₜ[K] collisionMultiplication K B b) s
  calc
    _ = (1 : N) * evaluationOnPairs evaluate (s, s) b := splitPair_tmul 1 b (s, s)
    _ = 1 * evaluate s (collisionMultiplication K B b) :=
      congrArg (fun z : N ↦ 1 * z)
        (AlgHom.congr_fun (collisionPairEvaluation_diagonal (evaluate s)) b)
    _ = _ := (split_tmul 1 (collisionMultiplication K B b) s).symm

variable [Fintype I] [FiniteDimensional K N] [IsGalois K N] [MulAction (N ≃ₐ[K] N) I]
  (equivariant : ∀ (g : N ≃ₐ[K] N) i b, evaluate (g • i) b = g (evaluate i b))

include equivariant

include split_tmul splitPair_tmul in
/-- Scalar extension of a cycle pushed along the geometric diagonal is
the split diagonal pushforward of its scalar extension. -/
theorem finiteFiberPullback_affineDiagonalToTensor (z : Cycles Y ℚ) :
    finiteFiberPullback (splitOrbitProjection K N P I splitPair) ℚ
        (finitePushforward (affineDiagonalToTensor K B) ℚ z) =
      SplitZeroCycles.pushforward N ℚ (fun s : I ↦ (s, s))
        (finiteFiberPullback (splitScalarExtensionProjection K N B I splitSingle) ℚ z) := by
  have hSquare :=
    affineDiagonal_splitScalarExtension K N B I evaluate splitSingle split_tmul splitPair splitPair_tmul
  have push := finitePushforward_splitScalarExtension K N P B I (I × I)
    (affineDiagonalToTensor K B) (affineDiagonalToTensor_toBase K B)
    (fun s ↦ (s, s)) (fun _ _ ↦ rfl) evaluate (evaluationOnPairs evaluate)
    equivariant (evaluationOnPairs_equivariant evaluate equivariant)
    splitSingle splitPair split_tmul splitPair_tmul hSquare.w
  simpa only [LinearMap.comp_apply, splitOrbitProjection, SplitZeroCycles.finitePushforward_eq_split]
    using LinearMap.congr_fun push z

variable [DecidableEq I]

/-- The geometric diagonal class pulls back to the split diagonal,
the unit for split Chow composition. -/
theorem splitOrbitChowPullback_affineDiagonalChowClass :
    letI : Finite Y := galoisPrimeSpectrum_finite K N I
      (galoisEquivariantEvaluationEquiv evaluate equivariant splitSingle split_tmul)
    letI : DiscreteTopology Y₂ := galoisPrimeSpectrum_discreteTopology K N (I × I)
      (galoisEquivariantEvaluationEquiv (evaluationOnPairs evaluate)
        (evaluationOnPairs_equivariant evaluate equivariant) splitPair splitPair_tmul)
    splitOrbitChowPullback K N P I splitPair (affineDiagonalChowClass K B) = 1 := by
  let : Finite Y := galoisPrimeSpectrum_finite K N I
    (galoisEquivariantEvaluationEquiv evaluate equivariant splitSingle split_tmul)
  let : DiscreteTopology Y₂ := galoisPrimeSpectrum_discreteTopology K N (I × I)
    (galoisEquivariantEvaluationEquiv (evaluationOnPairs evaluate)
      (evaluationOnPairs_equivariant evaluate equivariant) splitPair splitPair_tmul)
  let : Finite (scheme N I) := Finite.of_equiv I (labelEquivScheme N I)
  have h := finiteFiberPullback_affineDiagonalToTensor K N B I evaluate
    splitSingle split_tmul splitPair splitPair_tmul equivariant (fundamentalZeroCycle Y ℚ)
  have hPull := finiteFiberPullback_fundamentalZeroCycle
    (splitScalarExtensionProjection K N B I splitSingle) ℚ
  simp only [hPull, split_fundamentalZeroCycle_eq_sum N I] at h
  rw [affineDiagonalChowClass, splitOrbitChowPullback_classMap, h, one_eq_diagonal, diagonal,
    SplitZeroCycles.chowPushforward_classMap]

/-- The invariant matrix comparison sends the geometric full diagonal to
the identity matrix. -/
theorem baseChowInvariantAlgebraEquiv_affineDiagonalChowClass :
    letI : Finite Y := galoisPrimeSpectrum_finite K N I
      (galoisEquivariantEvaluationEquiv evaluate equivariant splitSingle split_tmul)
    letI : DiscreteTopology Y₂ := galoisPrimeSpectrum_discreteTopology K N (I × I)
      (galoisEquivariantEvaluationEquiv (evaluationOnPairs evaluate)
        (evaluationOnPairs_equivariant evaluate equivariant) splitPair splitPair_tmul)
    baseChowInvariantAlgebraEquiv K N P I (evaluationOnPairs evaluate)
      (evaluationOnPairs_equivariant evaluate equivariant) splitPair splitPair_tmul
      (affineDiagonalChowClass K B) = 1 := by
  have h := splitOrbitChowPullback_affineDiagonalChowClass K N B I evaluate
    splitSingle split_tmul splitPair splitPair_tmul equivariant
  apply Subtype.ext
  rw [baseChowInvariantAlgebraEquiv_coe, Subalgebra.coe_one, h, map_one]

end

end HodgeConjecture.SplitChowCorrespondence
