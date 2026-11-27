module

public import GaloisObstructionTheory.Hodge.Realization.Chow.FiniteEtaleChow
public import Mathlib.LinearAlgebra.Finsupp.Supported

@[expose] public section

/-!
# Ordinary zero-cycle classes and split Artin correspondences

The ordinary degree-zero cycle submodule is supported on integral closed
subschemes of dimension zero. On a discrete scheme these are all integral
supports and the principal-divisor relations have no generators. Passing
through the same cycle representatives identifies the ordinary quotient of
a finite split scheme with its labelled Chow group. Finite pushforward and
finite flat pullback use residue degrees and local fibre lengths.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory SchemeCycles SplitPointGeometry
open scoped TensorProduct

noncomputable section

universe u

namespace OrdinaryZeroChow

variable (X : Scheme.{u})

/-- Rational cycles whose nonzero coefficients have dimension-zero support. -/
def zeroCycles : Submodule ℚ (Cycles X ℚ) :=
  Finsupp.supported ℚ ℚ {W | topologicalKrullDim W.val.subscheme = 0}

variable [DiscreteTopology X]

/-- All integral supports of a discrete scheme have dimension zero. -/
def zeroCyclesEquiv : zeroCycles X ≃ₗ[ℚ] Cycles X ℚ where
  toFun := Subtype.val
  invFun c := ⟨c, fun {W} _ ↦ ZeroDimensionalChow.integralClosedSubscheme_dimension X W⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Principal-divisor relations restricted to the ordinary zero-cycle submodule. -/
def principalRelations : Submodule ℚ (zeroCycles X) :=
  (ZeroDimensionalChow.relations X ℚ).comap (zeroCycles X).subtype

theorem principalRelations_eq_bot : principalRelations X = ⊥ := by
  rw [principalRelations, ZeroDimensionalChow.relations_eq_bot,
    Submodule.comap_bot, Submodule.ker_subtype]

/-- Ordinary rational zero-cycles modulo principal divisors on integral curves. -/
abbrev Chow := zeroCycles X ⧸ principalRelations X

/-- The quotient map on homogeneous zero-cycles. -/
def classMap : zeroCycles X →ₗ[ℚ] Chow X := (principalRelations X).mkQ

/-- Recover the cycle representative by triviality of the principal relations. -/
def chowEquivCycles : Chow X ≃ₗ[ℚ] Cycles X ℚ :=
  ((principalRelations X).quotEquivOfEqBot (principalRelations_eq_bot X)).trans (zeroCyclesEquiv X)

@[simp]
theorem chowEquivCycles_classMap (c : zeroCycles X) :
    chowEquivCycles X (classMap X c) = c.val := rfl

/-- The ordinary quotient and the scheme's zero-dimensional Chow presentation. -/
def toZeroDimensionalChow : Chow X ≃ₗ[ℚ] ZeroDimensionalChow.Chow X ℚ :=
  (chowEquivCycles X).trans (ZeroDimensionalChow.chowEquivCycles X ℚ).symm

variable {X} {Y : Scheme.{u}} [DiscreteTopology Y] (f : X ⟶ Y) [IsFinite f]

/-- Finite pushforward on ordinary zero-cycles, weighted by residue degrees. -/
def pushforward : Chow X →ₗ[ℚ] Chow Y :=
  (chowEquivCycles Y).symm.toLinearMap.comp
    ((finitePushforward f ℚ).comp (chowEquivCycles X).toLinearMap)

/-- Flat pullback of relative dimension zero, weighted by the lengths of the fibres. -/
def flatPullback [Flat f] : Chow Y →ₗ[ℚ] Chow X :=
  (chowEquivCycles X).symm.toLinearMap.comp
    ((finiteFiberPullback f ℚ).comp (chowEquivCycles Y).toLinearMap)

end OrdinaryZeroChow

namespace SplitZeroCycles

variable (K I : Type u) [Field K] [Finite I]

/-- The ordinary and labelled quotients compare through identical representatives. -/
def ordinaryChowEquiv : OrdinaryZeroChow.Chow (scheme K I) ≃ₗ[ℚ] Chow K I ℚ :=
  (OrdinaryZeroChow.chowEquivCycles (scheme K I)).trans (chowEquivCycles K I ℚ).symm

@[simp]
theorem ordinaryChowEquiv_classMap (z : OrdinaryZeroChow.zeroCycles (scheme K I)) :
    ordinaryChowEquiv K I (OrdinaryZeroChow.classMap _ z) = classMap K I ℚ z.val := rfl

variable {I} {S : Type u} [Finite S]

theorem ordinaryChowEquiv_pushforward (f : S → I) (z : OrdinaryZeroChow.Chow (scheme K S)) :
    ordinaryChowEquiv K I (OrdinaryZeroChow.pushforward (mapOfFunction K f) z) =
      chowPushforward K ℚ f (ordinaryChowEquiv K S z) := by
  simp only [ordinaryChowEquiv, OrdinaryZeroChow.pushforward, chowPushforward, LinearMap.comp_apply,
    LinearEquiv.trans_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    finitePushforward_eq_split, chowEquivCycles_symm_apply, chowEquivCycles_classMap]

theorem ordinaryChowEquiv_pullback (f : S → I) (z : OrdinaryZeroChow.Chow (scheme K I)) :
    ordinaryChowEquiv K S (OrdinaryZeroChow.flatPullback (mapOfFunction K f) z) =
      chowPullback K ℚ f (ordinaryChowEquiv K I z) := by
  simp only [ordinaryChowEquiv, OrdinaryZeroChow.flatPullback, chowPullback, LinearMap.comp_apply,
    LinearEquiv.trans_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    finiteFiberPullback_eq_split, chowEquivCycles_symm_apply, chowEquivCycles_classMap]

end SplitZeroCycles

namespace SplitChowCorrespondence

variable (K N A I : Type u) [Field K] [Field N] [CommRing A] [Algebra K N] [Algebra K A]
  [Fintype I] [DecidableEq I] [FiniteDimensional K N] [Algebra.IsSeparable K N]
  [DiscreteTopology (Spec (CommRingCat.of A))]

/-- The Artin pullback to labelled correspondences factors through ordinary flat
pullback along the splitting-field projection, for every class on the base. -/
theorem ordinaryChowEquiv_splitOrbitProjection
    (split : N ⊗[K] A ≃ₐ[N] ((I × I) → N))
    (z : OrdinaryZeroChow.Chow (Spec (CommRingCat.of A))) :
    SplitZeroCycles.ordinaryChowEquiv N (I × I)
        (OrdinaryZeroChow.flatPullback (splitOrbitProjection K N A I split) z) =
      splitOrbitChowPullback K N A I split (OrdinaryZeroChow.toZeroDimensionalChow _ z) := by
  simp only [SplitZeroCycles.ordinaryChowEquiv, OrdinaryZeroChow.flatPullback,
    OrdinaryZeroChow.toZeroDimensionalChow, LinearEquiv.trans_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, SplitZeroCycles.chowEquivCycles_symm_apply,
    ZeroDimensionalChow.chowEquivCycles_symm_apply, splitOrbitChowPullback_classMap]

end SplitChowCorrespondence

end

end HodgeConjecture
