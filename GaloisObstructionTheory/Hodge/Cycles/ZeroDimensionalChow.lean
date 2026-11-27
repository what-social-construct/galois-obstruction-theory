module

public import GaloisObstructionTheory.Hodge.Cycles.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.KrullDimension

@[expose] public section

/-!
# Zero-dimensional Chow quotients

The relation index uses actual integral closed curves and units of
their function fields. For a discrete scheme, each integral closed
subscheme has dimension zero, so the index is empty. The Chow quotient
therefore identifies canonically with the cycle module. On a finite
étale scheme this computes the ordinary zero-cycle Chow group.
-/

set_option autoImplicit false

namespace HodgeConjecture.ZeroDimensionalChow

open AlgebraicGeometry TopologicalSpace Topology SchemeCycles

noncomputable section

universe u v

variable (X : Scheme.{u})

/-- Actual one-dimensional integral closed subschemes. -/
abbrev IntegralCurve :=
  {W : IntegralClosedSubscheme X // topologicalKrullDim W.val.subscheme = 1}

instance (C : IntegralCurve X) : IsIntegral C.val.val.subscheme := C.val.property

/-- An integral closed curve together with a unit of its function field. -/
def PrincipalDivisorData :=
  (C : IntegralCurve X) × (C.val.val.subscheme.functionField)ˣ

variable [DiscreteTopology X]

/-- Each actual integral closed support of a discrete scheme has dimension zero. -/
theorem integralClosedSubscheme_dimension (W : IntegralClosedSubscheme X) :
    topologicalKrullDim W.val.subscheme = 0 := by
  let : IsIntegral W.val.subscheme := W.property
  let : Nonempty (IrreducibleCloseds W.val.subscheme) :=
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
  exact le_antisymm
    (W.val.subschemeι.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans
      (topologicalKrullDim_zero_of_discreteTopology X))
    Order.krullDim_nonneg

instance integralCurve_isEmpty : IsEmpty (IntegralCurve X) := by
  refine ⟨fun C ↦ ?_⟩
  have h := C.property
  rw [integralClosedSubscheme_dimension] at h
  exact zero_ne_one h

instance principalDivisorData_isEmpty : IsEmpty (PrincipalDivisorData X) :=
  ⟨fun d ↦ isEmptyElim d.1⟩

variable (R : Type v) [CommRing R]

/-- The principal-divisor map has empty geometric domain. -/
def principalDivisor : PrincipalDivisorData X → Cycles X R :=
  isEmptyElim

/-- The span of the actual principal-divisor relations. -/
def relations : Submodule R (Cycles X R) :=
  Submodule.span R (Set.range (principalDivisor X R))

@[simp]
theorem relations_eq_bot : relations X R = ⊥ := by
  simp [relations, Set.range_eq_empty]

/-- Cycles modulo the principal-divisor relation submodule. -/
abbrev Chow := Cycles X R ⧸ relations X R

/-- The cycle-class quotient map. -/
def classMap : Cycles X R →ₗ[R] Chow X R :=
  (relations X R).mkQ

/-- The quotient identifies with the original cycle module. -/
def chowEquivCycles : Chow X R ≃ₗ[R] Cycles X R :=
  (relations X R).quotEquivOfEqBot (relations_eq_bot X R)

@[simp]
theorem chowEquivCycles_classMap (z : Cycles X R) :
    chowEquivCycles X R (classMap X R z) = z := rfl

@[simp]
theorem chowEquivCycles_symm_apply (z : Cycles X R) :
    (chowEquivCycles X R).symm z = classMap X R z := rfl

end

end HodgeConjecture.ZeroDimensionalChow
