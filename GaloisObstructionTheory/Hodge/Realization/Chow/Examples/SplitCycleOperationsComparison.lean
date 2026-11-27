module

public import GaloisObstructionTheory.Hodge.Correspondence.SplitCyclePushforward
public import GaloisObstructionTheory.Hodge.Cycles.FiniteEtaleCycleOperations
public import GaloisObstructionTheory.Hodge.Realization.Chow.Examples.SplitCycleOperations

public section

/-!
# Finite étale cycle operations in split coordinates

The maps on integral supports given by fibre lengths and residue degrees
agree with the existing operations on split point cycles. The coefficient
product agrees with intersection defined by pullback along the split
diagonal.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory SchemeCycles

noncomputable section

universe u

namespace SplitPointGeometry

/-- The reduced closure of a labelled split point is its integral component. -/
theorem pointSupport_label (K I : Type u) [Field K] [Finite I] (i : I) :
    pointSupport (scheme K I) (labelEquivScheme K I i) = pointIntegralSubscheme K I i := by
  let Z := pointIntegralSubscheme K I i
  have h : ambientGenericPoint Z = labelEquivScheme K I i := by
    have hmem := (ambientGenericPoint_isGenericPoint Z).mem
    change ambientGenericPoint Z ∈ ((pointInclusion K I i).ker.support : Set (scheme K I)) at hmem
    rw [Scheme.Hom.support_ker,
      (pointInclusion K I i).isClosedEmbedding.isClosed_range.closure_eq,
      range_pointInclusion] at hmem
    exact Set.mem_singleton_iff.mp hmem
  rw [← h, pointSupport_ambientGenericPoint]

end SplitPointGeometry

namespace SplitZeroCycles

open SplitPointGeometry

variable (K : Type u) [Field K]
variable {S I : Type u} [Finite S] [Finite I]

/-- The finite-fibre pullback is the split point-cycle pullback. -/
theorem finiteFiberPullback_eq_split (f : S → I) :
    finiteFiberPullback (mapOfFunction K f) ℚ = pullback K ℚ f := by
  apply LinearMap.ext
  intro z
  apply SplitZeroCycles.ext
  intro s
  rw [← coordinates_apply K S ℚ (pullback K ℚ f z) s, coordinates_pullback,
    coordinates_apply, ← pointSupport_label K S s, finiteFiberPullback_apply_pointSupport,
    finiteFiberMultiplicity_of_etale, Nat.cast_one, mul_one, mapOfFunction_label,
    pointSupport_label]

private theorem pointCycle_eq_fundamentalCycle (i : I) :
    pointCycle K I ℚ i = fundamentalCycle ℚ (pointSupport (scheme K I) (labelEquivScheme K I i)) := by
  simp only [pointCycle, pointSupport_label, fundamentalCycle]

/-- Finite pushforward is the split pushforward, since the residue degrees
of the maps of labelled components are one. -/
theorem finitePushforward_eq_split (f : S → I) :
    finitePushforward (mapOfFunction K f) ℚ = pushforward K ℚ f := by
  apply (Finsupp.basisSingleOne (R := ℚ)).ext
  intro W
  obtain ⟨s, rfl⟩ := (labelEquivIntegralClosedSubscheme K S).surjective W
  simp only [Finsupp.coe_basisSingleOne, labelEquivIntegralClosedSubscheme_apply]
  change finitePushforward (mapOfFunction K f) ℚ (pointCycle K S ℚ s) =
    pushforward K ℚ f (pointCycle K S ℚ s)
  rw [pushforward_pointCycle, pointCycle_eq_fundamentalCycle K s,
    finitePushforward_fundamentalCycle_point, mapOfFunction_residueDegree, one_nsmul,
    mapOfFunction_label, ← pointCycle_eq_fundamentalCycle K (f s)]

/-- On a split zero-dimensional scheme, diagonal intersection multiplies
the cycle coefficients at each integral support. -/
theorem cycleCoefficientProduct_eq_intersection (z w : Cycles K I ℚ) :
    cycleCoefficientProduct z w = intersection K ℚ z w := by
  apply SplitZeroCycles.ext
  intro i
  rw [cycleCoefficientProduct_apply, ← coordinates_apply K I ℚ (intersection K ℚ z w) i,
    coordinates_intersection]
  simp only [coordinates_apply]

/-- Passing to the split Chow quotient carries the coefficient product
to the Chow intersection. -/
theorem classMap_cycleCoefficientProduct (z w : Cycles K I ℚ) :
    classMap K I ℚ (cycleCoefficientProduct z w) =
      chowIntersection K ℚ (classMap K I ℚ z) (classMap K I ℚ w) := by
  apply (chowCoordinates K I ℚ).injective
  funext i
  simp only [chowCoordinates_classMap, chowCoordinates_intersection,
    cycleCoefficientProduct_eq_intersection, coordinates_intersection]

end SplitZeroCycles

end

end HodgeConjecture
