module

public import GaloisObstructionTheory.Hodge.Correspondence.SplitScalarExtension
public import GaloisObstructionTheory.Hodge.Cycles.FiniteFiberPullback
public import GaloisObstructionTheory.Hodge.Realization.Chow.Examples.SplitOrbitBasis

public section

/-!
# Pullback of base cycles to invariant matrices

The scalar-extension projection is finite étale. Pullback of an actual base
point cycle therefore gives each point over it with multiplicity one. Its
split Chow matrix is the indicator of the corresponding orbit of pairs.
These indicators identify the rational cycle space of the base with the
invariant matrix subspace.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitChowCorrespondence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CollisionIdeals
open HodgeConjecture.SchemeCycles HodgeConjecture.SplitPointGeometry
open OrbitMatrices
open scoped TensorProduct

noncomputable section

universe u

variable (K N A I : Type u) [Field K] [Field N] [CommRing A]
  [Algebra K N] [Algebra K A] [Fintype I]

local notation "G" => (N ≃ₐ[K] N)
local notation "Y" => Spec (CommRingCat.of A)
local notation "X" => scheme N (I × I)

/-- The projection from the split scheme to the original affine scheme,
using the supplied identification after scalar extension. -/
def splitOrbitProjection (split : N ⊗[K] A ≃ₐ[N] ((I × I) → N)) : X ⟶ Y :=
  splitScalarExtensionProjection K N A (I × I) split

instance splitOrbitProjection_finite [FiniteDimensional K N]
    (split : N ⊗[K] A ≃ₐ[N] ((I × I) → N)) : IsFinite (splitOrbitProjection K N A I split) :=
  inferInstanceAs (IsFinite (splitScalarExtensionProjection K N A (I × I) split))

instance splitOrbitProjection_etale [FiniteDimensional K N] [Algebra.IsSeparable K N]
    (split : N ⊗[K] A ≃ₐ[N] ((I × I) → N)) : Etale (splitOrbitProjection K N A I split) :=
  inferInstanceAs (Etale (splitScalarExtensionProjection K N A (I × I) split))

/-- Pull cycles back to the split scheme, take their Chow class, and read
its matrix in split correspondence coordinates. -/
def splitOrbitPullbackMatrix [FiniteDimensional K N] [DecidableEq I]
    (split : N ⊗[K] A ≃ₐ[N] ((I × I) → N)) : Cycles Y ℚ →ₗ[ℚ] Matrix I I ℚ :=
  (matrixAlgEquiv N I).toLinearMap.comp
    ((SplitZeroCycles.classMap N (I × I) ℚ).comp
      (finiteFiberPullback (splitOrbitProjection K N A I split) ℚ))

private theorem pointSupport_label (s : I × I) :
    pointSupport X (labelEquivScheme N (I × I) s) = pointIntegralSubscheme N (I × I) s := by
  let Z := pointIntegralSubscheme N (I × I) s
  have h : ambientGenericPoint Z = labelEquivScheme N (I × I) s := by
    have hmem := (ambientGenericPoint_isGenericPoint Z).mem
    change ambientGenericPoint Z ∈ ((pointInclusion N (I × I) s).ker.support : Set X) at hmem
    rw [Scheme.Hom.support_ker, (pointInclusion N (I × I) s).isClosedEmbedding.isClosed_range.closure_eq,
      range_pointInclusion] at hmem
    exact Set.mem_singleton_iff.mp hmem
  rw [← h, pointSupport_ambientGenericPoint]

variable [FiniteDimensional K N] [IsGalois K N] [MulAction (N ≃ₐ[K] N) I]

variable (evaluate : (I × I) → A →ₐ[K] N)
  (equivariant : ∀ (g : N ≃ₐ[K] N) s a, evaluate (g • s) a = g (evaluate s a))
  (split : N ⊗[K] A ≃ₐ[N] ((I × I) → N))
  (split_tmul : ∀ (n : N) (a : A) (s : I × I), split (n ⊗ₜ[K] a) s = n * evaluate s a)

include equivariant

/-- A labelled split point maps to the base point indexed by its orbit. -/
theorem splitOrbitProjection_point (s : I × I) :
    galoisPrimeSpectrumOrbitEquiv K N (I × I)
      (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
      ((splitOrbitProjection K N A I split).base (labelEquivScheme N (I × I) s)) =
      pairOrbit G I s.1 s.2 := by
  rcases s with ⟨i, j⟩
  simpa only [splitOrbitProjection, pairOrbit] using
    splitScalarExtensionProjection_point K N A (I × I) evaluate equivariant split split_tmul (i, j)

/-- The basis of integral supports corresponds to the basis of orbit
indicators via the closed-point classification. -/
def baseCycleInvariantMatrixEquiv : Cycles Y ℚ ≃ₗ[ℚ] InvariantMatrices G I :=
  (Finsupp.basisSingleOne (R := ℚ)).equiv (orbitBasis G I)
    ((pointEquivIntegralClosedSubscheme Y).symm.trans
      (galoisPrimeSpectrumOrbitEquiv K N (I × I)
        (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)))

@[simp]
theorem baseCycleInvariantMatrixEquiv_point (p : PrimeSpectrum A) :
    baseCycleInvariantMatrixEquiv K N A I evaluate equivariant split split_tmul
      (fundamentalCycle ℚ (pointSupport Y p)) =
      orbitBasis G I (galoisPrimeSpectrumOrbitEquiv K N (I × I)
        (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul) p) := by
  have h : Finsupp.basisSingleOne (R := ℚ) (pointSupport Y p) =
      fundamentalCycle ℚ (pointSupport Y p) := by simp [fundamentalCycle]
  rw [← h, baseCycleInvariantMatrixEquiv, Module.Basis.equiv_apply, Equiv.trans_apply]
  rw [show (pointEquivIntegralClosedSubscheme Y).symm (pointSupport Y p) = p from
    ambientGenericPoint_pointSupport Y p]
  rfl

variable [DecidableEq I]

/-- Pulling back the fundamental cycle of a base point gives the split Chow
correspondence supported on its pair orbit. -/
theorem classMap_finiteFiberPullback_basePoint (p : PrimeSpectrum A) :
    (SplitZeroCycles.classMap N (I × I) ℚ
      (finiteFiberPullback (splitOrbitProjection K N A I split) ℚ
        (fundamentalCycle ℚ (pointSupport Y p))) : EndAlgebra N I) =
      ofSplitOrbit N G I (galoisPrimeSpectrumOrbitEquiv K N (I × I)
        (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul) p) := by
  classical
  let orbit := galoisPrimeSpectrumOrbitEquiv K N (I × I)
    (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
  apply (matrixAlgEquiv N I).injective
  ext j i
  rw [matrixAlgEquiv_ofSplitOrbit_apply, matrixAlgEquiv_apply, matrixCoordinates_apply]
  rw [SplitZeroCycles.chowCoordinates_classMap, SplitZeroCycles.coordinates_apply,
    ← pointSupport_label N I, finiteFiberPullback_apply_pointSupport,
    finiteFiberMultiplicity_of_etale, Nat.cast_one, mul_one, fundamentalCycle, Finsupp.single_apply]
  have hOrbit := splitOrbitProjection_point K N A I evaluate equivariant split split_tmul (i, j)
  have hCondition :
      pointSupport Y p =
        pointSupport Y ((splitOrbitProjection K N A I split).base (labelEquivScheme N (I × I) (i, j))) ↔
      pairOrbit G I i j = orbit p := by
    change (pointEquivIntegralClosedSubscheme Y) p = (pointEquivIntegralClosedSubscheme Y) _ ↔ _
    rw [(pointEquivIntegralClosedSubscheme Y).injective.eq_iff]
    constructor
    · intro hp
      exact hOrbit.symm.trans (congrArg orbit hp.symm)
    · intro hp
      exact orbit.injective (hp.symm.trans hOrbit.symm)
  simp only [hCondition, orbit]

/-- The linear equivalence with invariant matrices is induced by actual
cycle pullback and the split Chow realization. -/
theorem baseCycleInvariantMatrixEquiv_subtype_comp :
    (InvariantMatrices G I).subtype.comp
      (baseCycleInvariantMatrixEquiv K N A I evaluate equivariant split split_tmul).toLinearMap =
      splitOrbitPullbackMatrix K N A I split := by
  apply (Finsupp.basisSingleOne (R := ℚ)).ext
  intro Z
  obtain ⟨p, rfl⟩ := (pointEquivIntegralClosedSubscheme Y).surjective Z
  simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply]
  change (baseCycleInvariantMatrixEquiv K N A I evaluate equivariant split split_tmul
    (fundamentalCycle ℚ (pointSupport Y p)) : Matrix I I ℚ) =
      matrixAlgEquiv N I (SplitZeroCycles.classMap N (I × I) ℚ
        (finiteFiberPullback (splitOrbitProjection K N A I split) ℚ
          (fundamentalCycle ℚ (pointSupport Y p))))
  rw [baseCycleInvariantMatrixEquiv_point, classMap_finiteFiberPullback_basePoint,
    matrixAlgEquiv_ofSplitOrbit]

end

end HodgeConjecture.SplitChowCorrespondence
