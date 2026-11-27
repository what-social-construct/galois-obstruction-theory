module

public import GaloisObstructionTheory.Hodge.Realization.Chow.SplitEulerRank

@[expose] public section

/-!
# Euler-rank cycles over the residue fields of closed points

On a finite discrete scheme a bounded complex of vector spaces over each
residue field gives an ordinary rational zero-cycle. The coefficient at a
closed point is its Euler rank computed over that point's residue field.
-/

set_option autoImplicit false

namespace HodgeConjecture.ResidueEulerRank

open AlgebraicGeometry SchemeCycles SplitEulerRank

noncomputable section

universe u

/-- A bounded representative over the residue field of each point of the scheme. -/
abbrev Family (X : Scheme.{u}) := (x : X) → BoundedComplex (X.residueField x)

variable (X : Scheme.{u}) [DiscreteTopology X]

/-- The coefficients of an ordinary zero-cycle class at the reduced closed points. -/
def coefficient : OrdinaryZeroChow.Chow X →ₗ[ℚ] (X → ℚ) where
  toFun z x := OrdinaryZeroChow.chowEquivCycles X z (pointSupport X x)
  map_add' z w := by ext x; simp
  map_smul' r z := by ext x; simp

theorem coefficient_apply (z : OrdinaryZeroChow.Chow X) (x : X) :
    coefficient X z x = OrdinaryZeroChow.chowEquivCycles X z (pointSupport X x) := rfl

/-- Point coefficients determine an ordinary zero-cycle class on a discrete scheme. -/
theorem chow_ext {X : Scheme.{u}} [DiscreteTopology X] {a b : OrdinaryZeroChow.Chow X}
    (h : ∀ x, coefficient X a x = coefficient X b x) : a = b := by
  apply (OrdinaryZeroChow.chowEquivCycles X).injective
  ext W
  simpa only [coefficient_apply, pointSupport_ambientGenericPoint]
    using h (ambientGenericPoint W)

variable [Finite X]

/-- The zero-cycle class with coefficient the Euler rank over each residue field. -/
def eulerRankClass (E : Family X) : OrdinaryZeroChow.Chow X := by
  let : Finite (IntegralClosedSubscheme X) :=
    Finite.of_equiv X (pointEquivIntegralClosedSubscheme X)
  exact (OrdinaryZeroChow.chowEquivCycles X).symm
    (Finsupp.equivFunOnFinite.symm (fun W ↦ ((E (ambientGenericPoint W)).complex.eulerChar : ℚ)))

@[simp] theorem eulerRankClass_coordinate (E : Family X) (x : X) :
    coefficient X (eulerRankClass X E) x = ((E x).complex.eulerChar : ℚ) := by
  rw [coefficient_apply, eulerRankClass, LinearEquiv.apply_symm_apply]
  change ((E (ambientGenericPoint (pointSupport X x))).complex.eulerChar : ℚ) = _
  rw [ambientGenericPoint_pointSupport]

/-- In degree zero the point coefficient is dimension over the residue field. -/
theorem eulerRankClass_coordinate_of_concentrated (E : Family X) (x : X)
    (h : ∀ i : ℤ, i ≠ 0 → Subsingleton ((E x).complex.X i)) :
    coefficient X (eulerRankClass X E) x =
      (Module.finrank (X.residueField x) ((E x).complex.X 0) : ℚ) := by
  rw [eulerRankClass_coordinate, eulerChar_eq_sum (E x) {0} (by simpa using h)]
  simp [ComplexShape.χ]

end

end HodgeConjecture.ResidueEulerRank
