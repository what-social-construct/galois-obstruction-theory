module

public import GaloisObstructionTheory.Hodge.Correspondence.TripleProjections
public import GaloisObstructionTheory.Hodge.Realization.Chow.ArtinChowProjector
public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionEtaleChart
public import GaloisObstructionTheory.Jacobian.General.Galois.CollisionPowerEvaluation
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian

@[expose] public section

/-!
# Rational Chow correspondences of the finite separable collision scheme

For a marked embedding into a finite Galois splitting field, evaluate both
copies of the collision algebra on their geometric sheets. This identifies
the Chow correspondences with the invariant matrices on pairs of sheets.
The actual partial diagonals, obtained by pushforward from the two clopen
pieces, act by the equal-pair indicator and its complement.
-/

set_option autoImplicit false
-- The triple collision algebra has six tensor factors over the ground field.
set_option synthInstance.maxSize 2048

namespace HodgeConjecture.SplitChowCorrespondence

open AlgebraicGeometry CollisionIdeals
open OrbitMatrices SplitPointGeometry
open scoped TensorProduct CollisionIdeals Classical

noncomputable section

universe u

variable (K L N : Type u) [Field K] [Field L] [Field N] [Algebra K L] [Algebra K N]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [FiniteDimensional K N] [IsGalois K N]

local notation "Σ" => (L →ₐ[K] N)
local notation "Sheets" => ((L →ₐ[K] N) × (L →ₐ[K] N))
local notation "C" => CollisionAlgebra K L
local notation "W" => Spec (CommRingCat.of (CollisionAlgebra K C))

local instance : Finite (Spec (CommRingCat.of L)) :=
  inferInstanceAs (Finite (PrimeSpectrum L))

local instance : Finite (Spec (CommRingCat.of C)) := by
  let : IsArtinianRing C := IsArtinianRing.of_finite K C
  exact inferInstanceAs (Finite (PrimeSpectrum C))

local instance : DiscreteTopology W := by
  let : IsArtinianRing (CollisionAlgebra K C) := IsArtinianRing.of_finite K _
  exact inferInstanceAs (DiscreteTopology (PrimeSpectrum (CollisionAlgebra K C)))

/-- The full sheet action identifies the rational Chow correspondences on the
collision scheme with all Galois-invariant matrices on its geometric points. -/
def collisionChowInvariantMatrixEquiv (ι : Σ) :
    ZeroDimensionalChow.Chow W ℚ ≃ₗ[ℚ] invariantMatrixAlgebra (N ≃ₐ[K] N) Sheets :=
  baseChowInvariantAlgebraEquiv K N (CollisionAlgebra K C) Sheets
    (collisionCorrespondenceEvaluation K L N)
    (collisionCorrespondenceEvaluation_equivariant K L N)
    (splitCollisionCorrespondenceEquiv K L N ι)
    (splitCollisionCorrespondenceEquiv_tmul K L N ι)

/-- In endomorphism coordinates the image consists of precisely the linear maps
on the sheet space that commute with every Galois permutation. -/
def collisionChowSheetActionEquiv (ι : Σ) :
    ZeroDimensionalChow.Chow W ℚ ≃ₗ[ℚ]
      Subalgebra.centralizer ℚ (Set.range (permutationMap (G := N ≃ₐ[K] N) (S := Sheets))) :=
  (collisionChowInvariantMatrixEquiv K L N ι).trans
    (invariantMatrixCentralizerEquiv (N ≃ₐ[K] N) Sheets).toLinearEquiv

/-- Acting on every geometric sheet detects equality of rational correspondences. -/
theorem collisionChowInvariantMatrixEquiv_eq_iff (ι : Σ) (a b : ZeroDimensionalChow.Chow W ℚ) :
    collisionChowInvariantMatrixEquiv K L N ι a =
      collisionChowInvariantMatrixEquiv K L N ι b ↔ a = b :=
  (collisionChowInvariantMatrixEquiv K L N ι).injective.eq_iff

/-- Pullback to the geometric triple, intersection, and pushforward along the
endpoint projection correspond to multiplication of invariant matrices. -/
theorem collisionChowInvariantMatrixEquiv_zeroChowComp (ι : Σ)
    (b a : ZeroDimensionalChow.Chow W ℚ) :
    collisionChowInvariantMatrixEquiv K L N ι
        (ZeroDimensionalChow.zeroChowComp (tripleProjection12 K C)
          (tripleProjection23 K C) (tripleProjection13 K C) b a) =
      collisionChowInvariantMatrixEquiv K L N ι b * collisionChowInvariantMatrixEquiv K L N ι a := by
  let : Algebra.Etale K L := algebraEtale_of_finiteSeparable K L
  let : Algebra.Etale K C := Algebra.Etale.comp K L C
  let eval := collisionSheetEvaluation K L N
  let splitPair := splitCollisionCorrespondenceEquiv K L N ι
  let splitTriple := splitCollisionTripleEquiv K L N ι
  have hPair := splitCollisionCorrespondenceEquiv_tmul K L N ι
  have hTriple := splitCollisionTripleEquiv_tmul K L N ι
  exact baseChowInvariantAlgebraEquiv_zeroChowComp K N (CollisionAlgebra K C) Sheets
    (collisionCorrespondenceEvaluation K L N) (collisionCorrespondenceEvaluation_equivariant K L N)
    splitPair hPair (C ⊗[K] (C ⊗[K] C))
    (tripleProjection12 K C) (tripleProjection23 K C) (tripleProjection13 K C)
    (tripleProjection13_toBase K C) splitTriple
    (collisionTripleEvaluation K L N) (collisionTripleEvaluation_equivariant K L N) hTriple
    (tripleProjection12_square K C N Sheets eval splitPair hPair splitTriple hTriple)
    (tripleProjection23_square K C N Sheets eval splitPair hPair splitTriple hTriple)
    (tripleProjection13_square K C N Sheets eval splitPair hPair splitTriple hTriple) b a

/-- The full diagonal correspondence acts as the identity on all geometric sheets. -/
theorem collisionChowInvariantMatrixEquiv_diagonal (ι : Σ) :
    collisionChowInvariantMatrixEquiv K L N ι (affineDiagonalChowClass K C) = 1 := by
  let h := minpoly_splits_of_normal_target K L N ι
  exact baseChowInvariantAlgebraEquiv_affineDiagonalChowClass K N C Sheets
    (collisionSheetEvaluation K L N)
    (splitPairEvaluationEquiv K L N h) (splitPairEvaluationEquiv_tmul K L N h)
    (splitCollisionCorrespondenceEquiv K L N ι) (splitCollisionCorrespondenceEquiv_tmul K L N ι)
    (collisionSheetEvaluation_equivariant K L N)

/-- The distinguished clopen component acts by retaining exactly the equal pairs. -/
theorem collisionChowInvariantMatrixEquiv_partialDiagonal (ι : Σ) :
    (collisionChowInvariantMatrixEquiv K L N ι (affinePartialDiagonalChowClass K L) :
      Matrix Sheets Sheets ℚ) = Matrix.diagonal (fun p : Sheets ↦ if p.1 = p.2 then 1 else 0) := by
  let h := minpoly_splits_of_normal_target K L N ι
  exact baseChowInvariantAlgebraEquiv_affinePartialDiagonalChowClass K L N Σ
    (fun i ↦ i) (fun _ _ _ ↦ rfl)
    (splitSheetEvaluationEquiv K L N h) (splitSheetEvaluationEquiv_tmul K L N h)
    (splitPairEvaluationEquiv K L N h) (splitPairEvaluationEquiv_tmul K L N h)
    (splitCollisionCorrespondenceEquiv K L N ι) (splitCollisionCorrespondenceEquiv_tmul K L N ι)

/-- The partial diagonal supported on the residual component acts by retaining
exactly the unequal pairs. -/
theorem collisionChowInvariantMatrixEquiv_residualDiagonal (ι : Σ) :
    (collisionChowInvariantMatrixEquiv K L N ι (affineResidualDiagonalChowClass K L) :
      Matrix Sheets Sheets ℚ) = 1 - Matrix.diagonal (fun p : Sheets ↦ if p.1 = p.2 then 1 else 0) := by
  let h := minpoly_splits_of_normal_target K L N ι
  exact baseChowInvariantAlgebraEquiv_affineResidualDiagonalChowClass K L N Σ
    (fun i ↦ i) (fun _ _ _ ↦ rfl)
    (splitSheetEvaluationEquiv K L N h) (splitSheetEvaluationEquiv_tmul K L N h)
    (splitPairEvaluationEquiv K L N h) (splitPairEvaluationEquiv_tmul K L N h)
    (splitCollisionCorrespondenceEquiv K L N ι) (splitCollisionCorrespondenceEquiv_tmul K L N ι)

end

end HodgeConjecture.SplitChowCorrespondence
