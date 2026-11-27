module

public import GaloisObstructionTheory.Hodge.Cycles.FiniteFiberPullback

@[expose] public section

/-!
# Coefficients under finite étale pullback

Finite étale pullback reads the coefficient of the image point. It
therefore preserves coefficientwise products and commutes in every
commuting square of finite étale morphisms.
-/

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u v

/-- Under finite étale pullback, the image point's coefficient is used
with multiplicity one. -/
@[simp]
theorem finiteFiberPullback_apply_of_etale {X Y : Scheme.{u}}
    (f : X ⟶ Y) (R : Type v) [Semiring R] [IsFinite f] [Etale f]
    (c : Cycles Y R) (W : IntegralClosedSubscheme X) :
    finiteFiberPullback f R c W = c (pointSupport Y (f.base (ambientGenericPoint W))) := by
  rw [finiteFiberPullback_apply, finiteFiberMultiplicity_of_etale, Nat.cast_one, mul_one]

/-- Multiply the two coefficients at each integral support. On a finite
étale scheme this is the coefficient formula for zero-cycle intersection. -/
def cycleCoefficientProduct {X : Scheme.{u}} {R : Type v} [Semiring R]
    (a b : Cycles X R) : Cycles X R :=
  Finsupp.zipWith (· * ·) (zero_mul 0) a b

@[simp]
theorem cycleCoefficientProduct_apply {X : Scheme.{u}} {R : Type v} [Semiring R]
    (a b : Cycles X R) (W : IntegralClosedSubscheme X) :
    cycleCoefficientProduct a b W = a W * b W :=
  Finsupp.zipWith_apply

/-- Distinct closed points have empty scheme-theoretic intersection.
The ideal sheaf of their intersection is the sum of their ideals. -/
theorem pointSupport_ideal_sup_eq_top_of_closed_ne (X : Scheme.{u}) {x y : X}
    (hx : IsClosed ({x} : Set X)) (hy : IsClosed ({y} : Set X)) (hxy : x ≠ y) :
    (pointSupport X x).val ⊔ (pointSupport X y).val = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  apply SetLike.coe_injective
  simp only [Scheme.IdealSheafData.support_sup, Closeds.coe_inf, pointSupport_support,
    Closeds.coe_closure, hx.closure_eq, hy.closure_eq, Closeds.coe_bot]
  exact Set.inter_singleton_eq_empty.mpr (by simpa only [Set.mem_singleton_iff] using hxy.symm)

open Classical in
/-- Point generators multiply to the same generator on a match and to
zero otherwise. For closed points these are the two scheme-theoretic
intersections, by idempotence of ideal sum and disjointness. -/
theorem cycleCoefficientProduct_fundamentalCycle_point (X : Scheme.{u})
    (R : Type v) [Semiring R] (x y : X) :
    cycleCoefficientProduct (fundamentalCycle R (pointSupport X x))
        (fundamentalCycle R (pointSupport X y)) =
      if x = y then fundamentalCycle R (pointSupport X x) else 0 := by
  by_cases hxy : x = y
  · subst y
    simp [cycleCoefficientProduct, fundamentalCycle]
  · rw [if_neg hxy]
    have hs : pointSupport X x ≠ pointSupport X y :=
      fun h ↦ hxy ((pointEquivIntegralClosedSubscheme X).injective h)
    apply Finsupp.ext
    intro W
    by_cases h : pointSupport X x = W
    · have h' : pointSupport X y ≠ W := fun h' ↦ hs (h.trans h'.symm)
      simp [fundamentalCycle, Finsupp.single_apply, h, h']
    · simp [fundamentalCycle, Finsupp.single_apply, h]

/-- Finite étale pullback respects the coefficientwise cycle product. -/
theorem finiteFiberPullback_cycleCoefficientProduct {X Y : Scheme.{u}}
    (f : X ⟶ Y) (R : Type v) [Semiring R] [IsFinite f] [Etale f]
    (a b : Cycles Y R) :
    finiteFiberPullback f R (cycleCoefficientProduct a b) =
      cycleCoefficientProduct (finiteFiberPullback f R a) (finiteFiberPullback f R b) := by
  apply Finsupp.ext
  intro W
  simp only [finiteFiberPullback_apply_of_etale, cycleCoefficientProduct_apply]

/-- A commuting square of finite étale morphisms induces a commuting
square of pullbacks on cycles. -/
theorem finiteFiberPullback_etale_square {X Y X' Y' : Scheme.{u}}
    (R : Type v) [Semiring R] (f : X ⟶ Y) (f' : X' ⟶ Y') (pX : X' ⟶ X) (pY : Y' ⟶ Y)
    [IsFinite f] [Etale f] [IsFinite f'] [Etale f']
    [IsFinite pX] [Etale pX] [IsFinite pY] [Etale pY] (h : pX ≫ f = f' ≫ pY) :
    (finiteFiberPullback pX R).comp (finiteFiberPullback f R) =
      (finiteFiberPullback f' R).comp (finiteFiberPullback pY R) := by
  apply LinearMap.ext
  intro c
  apply Finsupp.ext
  intro W
  simp only [LinearMap.comp_apply, finiteFiberPullback_apply_of_etale,
    ambientGenericPoint_pointSupport]
  have hpoint := congrArg (fun m : X' ⟶ Y ↦ m.base (ambientGenericPoint W)) h
  simpa only [Scheme.Hom.comp_apply] using congrArg (fun y : Y ↦ c (pointSupport Y y)) hpoint

end

end HodgeConjecture.SchemeCycles
