module

public import GaloisObstructionTheory.Hodge.LinearAlgebra.OrbitMatrices
public import GaloisObstructionTheory.Hodge.Realization.Chow.Examples.SplitChowAlgebra

public section

/-!
# Orbit sums on split Chow correspondences

The carrier of a pair orbit gives a finite split scheme with its two point
maps. The associated correspondence has the indicator matrix of that orbit.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitChowCorrespondence

open OrbitMatrices
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] (G : Type*) [Group G]
variable (I : Type u) [Fintype I] [DecidableEq I] [MulAction G I]

private abbrev orbitFiber (q : PairOrbits G I) := {p : I × I // pairOrbit G I p.1 p.2 = q}

/-- Push forward the fundamental cycle of the split scheme on one pair orbit. -/
def ofSplitOrbit (q : PairOrbits G I) : EndAlgebra K I := by
  classical
  exact ofSplitSpan K I (fun p : orbitFiber G I q ↦ p.val.1) (fun p : orbitFiber G I q ↦ p.val.2)

open Classical in
/-- The orbit correspondence has coefficient one at each pair in its orbit. -/
theorem matrixAlgEquiv_ofSplitOrbit_apply (q : PairOrbits G I) (j i : I) :
    matrixAlgEquiv K I (ofSplitOrbit K G I q) j i =
      if pairOrbit G I i j = q then 1 else 0 := by
  classical
  rw [ofSplitOrbit, matrixAlgEquiv_ofSplitSpan, FiniteSpanMatrix.matrix_apply]
  by_cases h : pairOrbit G I i j = q
  · let p : orbitFiber G I q := ⟨(i, j), h⟩
    rw [Finset.sum_eq_single p]
    · simp [p, h]
    · intro p' _ hp'
      apply ite_eq_right
      rintro ⟨hj, hi⟩
      exact hp' (Subtype.ext (Prod.ext hi hj))
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro p _
    apply ite_eq_right
    rintro ⟨hj, hi⟩
    have hp : (p : I × I) = (i, j) := Prod.ext hi hj
    have hclass := p.property
    change pairOrbit G I p.val.1 p.val.2 = q at hclass
    rw [hp] at hclass
    exact h hclass

/-- The fundamental orbit correspondences realize the coordinate basis vectors. -/
theorem matrixAlgEquiv_ofSplitOrbit (q : PairOrbits G I) :
    matrixAlgEquiv K I (ofSplitOrbit K G I q) =
      (orbitBasis G I q : Matrix I I ℚ) := by
  ext j i
  rw [matrixAlgEquiv_ofSplitOrbit_apply, orbitBasis_apply]

end

end HodgeConjecture.SplitChowCorrespondence
