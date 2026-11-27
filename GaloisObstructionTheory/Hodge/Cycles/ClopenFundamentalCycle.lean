module

public import GaloisObstructionTheory.Hodge.Cycles.FinitePushforward
public import GaloisObstructionTheory.Hodge.Cycles.FundamentalZeroCycle

@[expose] public section

/-!
# Fundamental cycles under clopen decomposition

Finite open immersions extend the coefficient-one cycle by zero. If their
ranges are complementary, the two pushforwards add to the ambient cycle.
-/

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u v

/-- An empty scheme has zero fundamental cycle. -/
theorem fundamentalZeroCycle_eq_zero_of_isEmpty (X : Scheme.{u}) (R : Type v)
    [Semiring R] [IsEmpty X] : fundamentalZeroCycle X R = 0 := by
  apply Finsupp.ext
  intro W
  exact isEmptyElim (ambientGenericPoint W)

open Classical in
/-- The pushforward of the coefficient-one cycle of a finite open immersion
has coefficient one exactly on the image. -/
theorem finitePushforward_fundamentalZeroCycle_apply_of_isOpenImmersion
    {X Y : Scheme.{u}} (f : X ⟶ Y) (R : Type v) [CommSemiring R]
    [Finite X] [IsFinite f] [IsOpenImmersion f] (y : Y) :
    finitePushforward f R (fundamentalZeroCycle X R) (pointSupport Y y) =
      if y ∈ Set.range f then 1 else 0 := by
  rw [finitePushforward_apply_pointSupport]
  simp only [residueDegree_of_isOpenImmersion, fundamentalZeroCycle_apply, Nat.cast_one, one_mul]
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, hx⟩ := hy
    let x₀ : {x : X // f.base x = y} := ⟨x, hx⟩
    rw [ite_eq_left ⟨x, hx⟩]
    refine finsum_eq_single _ x₀ ?_
    intro x' hne
    exact (hne (Subtype.ext (f.isOpenEmbedding.injective (x'.property.trans hx.symm)))).elim
  · rw [ite_eq_right hy]
    exact finsum_eq_zero_of_forall_eq_zero (fun x ↦ (hy ⟨x, x.property⟩).elim)

/-- Complementary finite open immersions decompose the ambient coefficient-one
cycle as the sum of the pushforwards from the two components. -/
theorem finitePushforward_fundamentalZeroCycle_add_of_isCompl
    {X Z Y : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) (R : Type v) [CommSemiring R]
    [Finite X] [Finite Z] [Finite Y] [IsFinite f] [IsFinite g]
    [IsOpenImmersion f] [IsOpenImmersion g] (h : IsCompl (Set.range f) (Set.range g)) :
    finitePushforward f R (fundamentalZeroCycle X R) +
      finitePushforward g R (fundamentalZeroCycle Z R) = fundamentalZeroCycle Y R := by
  classical
  apply Finsupp.ext
  intro W
  obtain ⟨y, hy⟩ := (pointEquivIntegralClosedSubscheme Y).surjective W
  change pointSupport Y y = W at hy
  rw [← hy, Finsupp.add_apply,
    finitePushforward_fundamentalZeroCycle_apply_of_isOpenImmersion f R y,
    finitePushforward_fundamentalZeroCycle_apply_of_isOpenImmersion g R y,
    fundamentalZeroCycle_apply]
  have hg : y ∈ Set.range g ↔ y ∉ Set.range f := by
    rw [← h.compl_eq, Set.mem_compl_iff]
  by_cases hy : y ∈ Set.range f <;> simp [hy, hg]

end

end HodgeConjecture.SchemeCycles
