module

public import GaloisObstructionTheory.Hodge.Cycles.FiniteEtaleCycleOperations

@[expose] public section

/-!
# Fundamental zero-cycles of reduced finite schemes

The coefficient-one cycle uses the reduced closures of all the points of a
finite scheme. On a reduced finite scheme, this is its fundamental cycle.
Finite étale pullback preserves these coefficients.
-/

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u v

/-- The cycle with coefficient one at every integral closed support. -/
def fundamentalZeroCycle (X : Scheme.{u}) (R : Type v) [Semiring R] [Finite X] :
    Cycles X R := by
  let : Finite (IntegralClosedSubscheme X) :=
    Finite.of_equiv X (pointEquivIntegralClosedSubscheme X)
  exact Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)

@[simp]
theorem fundamentalZeroCycle_apply (X : Scheme.{u}) (R : Type v) [Semiring R]
    [Finite X] (W : IntegralClosedSubscheme X) : fundamentalZeroCycle X R W = 1 :=
  rfl

/-- Finite étale pullback preserves the coefficient-one cycle. -/
theorem finiteFiberPullback_fundamentalZeroCycle {X Y : Scheme.{u}} (f : X ⟶ Y)
    (R : Type v) [Semiring R] [Finite X] [Finite Y] [IsFinite f] [Etale f] :
    finiteFiberPullback f R (fundamentalZeroCycle Y R) = fundamentalZeroCycle X R := by
  apply Finsupp.ext
  intro W
  simp only [finiteFiberPullback_apply_of_etale, fundamentalZeroCycle_apply]

end

end HodgeConjecture.SchemeCycles
