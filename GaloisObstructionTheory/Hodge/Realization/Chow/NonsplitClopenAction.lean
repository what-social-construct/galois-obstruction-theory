module

public import GaloisObstructionTheory.Hodge.Realization.Chow.Examples.SplitOrdinaryChow

@[expose] public section

/-!
# Clopen push-pull on ordinary rational zero-cycles

On a discrete scheme, the Chow class of a zero-cycle is determined by its
point coefficients. A finite open immersion has residue degree one and
étale fiber multiplicity one. Its pushforward after pullback therefore
retains the coefficients on the image.
-/

set_option autoImplicit false

namespace HodgeConjecture.OrdinaryZeroChow

open AlgebraicGeometry CategoryTheory SchemeCycles

noncomputable section

universe u

variable {U Y : Scheme.{u}} [DiscreteTopology Y]
  (j : U ⟶ Y) [IsFinite j] [IsOpenImmersion j]

/-- Flat pullback to a clopen subscheme followed by finite pushforward. -/
def clopenProjector : Chow Y →ₗ[ℚ] Chow Y := by
  let : DiscreteTopology U := j.isOpenEmbedding.isEmbedding.discreteTopology
  exact (pushforward j).comp (flatPullback j)

/-- Clopen push-pull retains the coefficient of a point exactly on the image. -/
theorem clopenProjector_coefficient (z : Chow Y) (y : Y) :
    chowEquivCycles Y (clopenProjector j z) (pointSupport Y y) =
      (Set.range j).indicator (fun y' ↦ chowEquivCycles Y z (pointSupport Y y')) y := by
  classical
  simp only [clopenProjector, pushforward, flatPullback, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, finitePushforward_apply_pointSupport,
    residueDegree_of_isOpenImmersion, Nat.cast_one, one_mul, finiteFiberPullback_apply_pointSupport,
    finiteFiberMultiplicity_of_etale, mul_one]
  by_cases hy : y ∈ Set.range j
  · obtain ⟨x, hx⟩ := hy
    let x₀ : {x : U // j.base x = y} := ⟨x, hx⟩
    rw [Set.indicator_of_mem (show y ∈ Set.range j from ⟨x, hx⟩), finsum_eq_single _ x₀]
    · exact congrArg (fun y' ↦ chowEquivCycles Y z (pointSupport Y y')) hx
    · intro x' hne
      exact (hne (Subtype.ext (j.isOpenEmbedding.injective (x'.property.trans hx.symm)))).elim
  · rw [Set.indicator_of_notMem hy]
    exact finsum_eq_zero_of_forall_eq_zero fun x ↦ (hy ⟨x, x.property⟩).elim

/-- Two complementary clopen push-pull operations recover the original Chow class. -/
theorem clopenProjector_add_of_isCompl {V : Scheme.{u}} (j' : V ⟶ Y)
    [IsFinite j'] [IsOpenImmersion j'] (h : IsCompl (Set.range j) (Set.range j')) (z : Chow Y) :
    clopenProjector j z + clopenProjector j' z = z := by
  apply (chowEquivCycles Y).injective
  apply Finsupp.ext
  intro W
  obtain ⟨y, rfl⟩ := (pointEquivIntegralClosedSubscheme Y).surjective W
  change chowEquivCycles Y (clopenProjector j z + clopenProjector j' z) (pointSupport Y y) =
    chowEquivCycles Y z (pointSupport Y y)
  rw [map_add, Finsupp.add_apply, clopenProjector_coefficient, clopenProjector_coefficient,
    ← h.compl_eq]
  by_cases hy : y ∈ Set.range j <;> simp [Set.indicator, hy]

end

end HodgeConjecture.OrdinaryZeroChow
