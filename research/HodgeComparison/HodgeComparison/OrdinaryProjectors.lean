module

public import HodgeConjecture.Realization.Chow.Examples.SplitOrdinaryChow
public import HodgeConjecture.Realization.Chow.Examples.SplitChowDiagonal

@[expose] public section

/-!
# Partial diagonals in ordinary rational Chow groups

On a finite split scheme the ordinary degree-zero point cycle with weights
`w` pushes along the scheme diagonal to a correspondence with matrix
`Matrix.diagonal w`. This uses the structurally graded Chow quotient and
its finite pushforward in the Hodge library.
-/

namespace GaloisObstructionTheory.HodgeComparison

open HodgeConjecture SplitChowCorrespondence SplitPointGeometry
open SplitZeroCycles SplitChowDiagonal

noncomputable section

universe u

variable (K S : Type u) [Field K] [Fintype S] [DecidableEq S]

/-- The ordinary Chow class of the weighted sum of the reduced points. -/
def ordinaryClassOfWeights (w : S → ℚ) : OrdinaryChow K S :=
  SchemeCycles.rationalClassMap (ordinaryDimensionFunction K S) 0
    ((ordinaryCyclesEquiv K S (toBase K S)).symm (cyclesOfFunction K S w))

/-- Ordinary diagonal pushforward has the weighted diagonal as its matrix. -/
theorem ordinaryDiagonal_matrix (w : S → ℚ) :
    matrixAlgEquiv K S (ordinaryChowEquiv K (S × S)
      (ordinaryChowPushforward K (fun s : S ↦ (s, s)) (ordinaryClassOfWeights K S w))) =
      Matrix.diagonal w := by
  rw [ordinaryChowEquiv_pushforward, ordinaryClassOfWeights, ordinaryChowEquiv_rationalClassMap]
  exact matrix_diagonalLinear K S w

/-- For the complement of a sheet indicator the correspondence has matrix
`1 - Matrix.diagonal w`. -/
theorem ordinaryComplementDiagonal_matrix (w : S → ℚ) :
    matrixAlgEquiv K S (ordinaryChowEquiv K (S × S)
      (ordinaryChowPushforward K (fun s : S ↦ (s, s)) (ordinaryClassOfWeights K S (1 - w)))) =
      1 - Matrix.diagonal w := by
  rw [ordinaryDiagonal_matrix]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.sub_apply]
  · simp [Matrix.sub_apply, hij]

end

end GaloisObstructionTheory.HodgeComparison
