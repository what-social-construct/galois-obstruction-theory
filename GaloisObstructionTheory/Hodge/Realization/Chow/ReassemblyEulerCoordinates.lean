module

public import GaloisObstructionTheory.Hodge.Realization.Chow.BoundedProjectiveReassembly
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Fiber coordinates of the Euler class of a reassembled complex

A strict interval bound for the reassembled complex is also an interval
bound in every residue fiber. Degreewise evaluation then computes the
Euler characteristic from the ranks of the base-changed projective terms.
-/

set_option autoImplicit false

namespace HodgeConjecture.ResidueComplexReassembly

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

noncomputable section

universe u
variable (A : Type u) [CommRing A] [IsArtinianRing A] [_root_.IsReduced A]
local notation "Y" => Spec (CommRingCat.of A)
attribute [local instance] affineResidueAlgebra

/-- At a point, the alternating ranks of the reassembled terms give the original Euler rank. -/
theorem eulerChar_eq_sum_fiberRanks
    (F : ResiduePerfectK0.Family (fun x : Y ↦ ↥((Y).residueField x)))
    (x : Y) (a b : ℤ)
    (ha : (product A (fun y ↦ (F y).complex)).IsStrictlyGE a)
    (hb : (product A (fun y ↦ (F y).complex)).IsStrictlyLE b) :
    (F x).complex.eulerChar = ∑ i ∈ Finset.Icc a b, (i.negOnePow : ℤ) *
      (Module.finrank ((Y).residueField x)
        (((Y).residueField x) ⊗[A] (product A (fun y ↦ (F y).complex)).X i)) := by
  let Q := product A (fun y ↦ (F y).complex)
  let e (i : ℤ) : (((Y).residueField x) ⊗[A] Q.X i) ≃ₗ[((Y).residueField x)] (F x).complex.X i :=
    ResidueFiberReassembly.equiv A (fun y ↦ (F y).complex.X i) x
  have hzero (i : ℤ) (hi : i ∉ Finset.Icc a b) : Subsingleton ((F x).complex.X i) := by
    have hQi : Limits.IsZero (Q.X i) := by
      by_cases h : i < a
      · exact (Q.isStrictlyGE_iff a).mp ha i h
      · exact (Q.isStrictlyLE_iff b).mp hb i (by
          by_contra! hle
          exact hi (Finset.mem_Icc.mpr ⟨le_of_not_gt h, hle⟩))
    let : Subsingleton (Q.X i) := ModuleCat.isZero_iff_subsingleton.mp hQi
    exact (e i).symm.injective.subsingleton
  rw [SplitEulerRank.eulerChar_eq_sum (F x) (Finset.Icc a b) hzero]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (e i).finrank_eq]
  rfl

end

end HodgeConjecture.ResidueComplexReassembly
