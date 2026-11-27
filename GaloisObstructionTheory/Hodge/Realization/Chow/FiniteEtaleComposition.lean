module

public import GaloisObstructionTheory.Hodge.Realization.Chow.Examples.SplitChowComposition
public import GaloisObstructionTheory.Hodge.Realization.Chow.Examples.SplitCycleOperationsComparison

public section

/-!
# Finite étale correspondence composition after scalar extension

The zero-cycle composition uses the two projection pullbacks, the
coefficient product on the triple product, and the residue-degree
pushforward. Compatible scalar-extension presentations carry this
operation to the split Chow composition.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

noncomputable section

universe u

namespace SchemeCycles

/-- The zero-dimensional composition formula uses the two pair pullbacks,
the coefficient product on the triple, and the endpoint pushforward. -/
@[expose]
def zeroCycleComp {X12 X23 X13 U : Scheme.{u}}
    (p12 : U ⟶ X12) (p23 : U ⟶ X23) (p13 : U ⟶ X13)
    [IsFinite p12] [IsFinite p23] [IsFinite p13]
    (b : Cycles X23 ℚ) (a : Cycles X12 ℚ) : Cycles X13 ℚ :=
  finitePushforward p13 ℚ
    (cycleCoefficientProduct (finiteFiberPullback p12 ℚ a) (finiteFiberPullback p23 ℚ b))

end SchemeCycles

namespace SplitChowCorrespondence

open SchemeCycles SplitPointGeometry

variable {K N A12 A23 A13 B I J L : Type u}
  [Field K] [Field N] [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
  [CommRing A12] [CommRing A23] [CommRing A13] [CommRing B]
  [Algebra K A12] [Algebra K A23] [Algebra K A13] [Algebra K B]
  [Finite I] [Finite J] [Finite L]
  [MulAction (N ≃ₐ[K] N) I] [MulAction (N ≃ₐ[K] N) J] [MulAction (N ≃ₐ[K] N) L]

local notation "X12" => Spec (CommRingCat.of A12)
local notation "X23" => Spec (CommRingCat.of A23)
local notation "X13" => Spec (CommRingCat.of A13)
local notation "U" => Spec (CommRingCat.of B)

/-- The pull–intersection–push composition on compatible base pair and
triple presentations becomes the split Chow composition. -/
theorem classMap_zeroCycleComp_splitScalarExtension
    (p12 : U ⟶ X12) (p23 : U ⟶ X23) (p13 : U ⟶ X13)
    [IsFinite p12] [Etale p12] [IsFinite p23] [Etale p23] [IsFinite p13]
    (hp13 : p13 ≫ Spec.map (CommRingCat.ofHom (algebraMap K A13)) =
      Spec.map (CommRingCat.ofHom (algebraMap K B)))
    (split12 : N ⊗[K] A12 ≃ₐ[N] ((I × J) → N))
    (split23 : N ⊗[K] A23 ≃ₐ[N] ((J × L) → N))
    (split13 : N ⊗[K] A13 ≃ₐ[N] ((I × L) → N))
    (split123 : N ⊗[K] B ≃ₐ[N] ((I × J × L) → N))
    (eval123 : (I × J × L) → B →ₐ[K] N) (eval13 : (I × L) → A13 →ₐ[K] N)
    (heq123 : ∀ (g : N ≃ₐ[K] N) t b, eval123 (g • t) b = g (eval123 t b))
    (heq13 : ∀ (g : N ≃ₐ[K] N) s a, eval13 (g • s) a = g (eval13 s a))
    (htmul123 : ∀ (n : N) (b : B) (t : I × J × L),
      split123 (n ⊗ₜ[K] b) t = n * eval123 t b)
    (htmul13 : ∀ (n : N) (a : A13) (s : I × L),
      split13 (n ⊗ₜ[K] a) s = n * eval13 s a)
    (h12 : mapOfFunction N (fun t : I × J × L ↦ (t.1, t.2.1)) ≫
      splitScalarExtensionProjection K N A12 (I × J) split12 =
      splitScalarExtensionProjection K N B (I × J × L) split123 ≫ p12)
    (h23 : mapOfFunction N (fun t : I × J × L ↦ (t.2.1, t.2.2)) ≫
      splitScalarExtensionProjection K N A23 (J × L) split23 =
      splitScalarExtensionProjection K N B (I × J × L) split123 ≫ p23)
    (h13 : mapOfFunction N (fun t : I × J × L ↦ (t.1, t.2.2)) ≫
      splitScalarExtensionProjection K N A13 (I × L) split13 =
      splitScalarExtensionProjection K N B (I × J × L) split123 ≫ p13)
    (b : Cycles X23 ℚ) (a : Cycles X12 ℚ) :
    SplitZeroCycles.classMap N (I × L) ℚ
      (finiteFiberPullback (splitScalarExtensionProjection K N A13 (I × L) split13) ℚ
        (zeroCycleComp p12 p23 p13 b a)) =
      comp N
        (SplitZeroCycles.classMap N (J × L) ℚ
          (finiteFiberPullback (splitScalarExtensionProjection K N A23 (J × L) split23) ℚ b))
        (SplitZeroCycles.classMap N (I × J) ℚ
          (finiteFiberPullback (splitScalarExtensionProjection K N A12 (I × J) split12) ℚ a)) := by
  have push := finitePushforward_splitScalarExtension K N A13 B (I × J × L) (I × L)
    p13 hp13 (fun t ↦ (t.1, t.2.2)) (fun _ _ ↦ rfl)
    eval123 eval13 heq123 heq13 split123 split13 htmul123 htmul13 h13
  have pushApply (c : Cycles U ℚ) := LinearMap.congr_fun push c
  have pull12 := LinearMap.congr_fun (finiteFiberPullback_etale_square ℚ p12
    (mapOfFunction N (fun t : I × J × L ↦ (t.1, t.2.1)))
    (splitScalarExtensionProjection K N B (I × J × L) split123)
    (splitScalarExtensionProjection K N A12 (I × J) split12) h12.symm) a
  have pull23 := LinearMap.congr_fun (finiteFiberPullback_etale_square ℚ p23
    (mapOfFunction N (fun t : I × J × L ↦ (t.2.1, t.2.2)))
    (splitScalarExtensionProjection K N B (I × J × L) split123)
    (splitScalarExtensionProjection K N A23 (J × L) split23) h23.symm) b
  simp only [LinearMap.comp_apply] at pushApply pull12 pull23
  rw [zeroCycleComp, pushApply, finiteFiberPullback_cycleCoefficientProduct, pull12, pull23]
  simp only [SplitZeroCycles.finitePushforward_eq_split, SplitZeroCycles.finiteFiberPullback_eq_split,
    comp, SplitZeroCycles.chowPullback_classMap, ← SplitZeroCycles.classMap_cycleCoefficientProduct,
    SplitZeroCycles.chowPushforward_classMap]

end SplitChowCorrespondence

end

end HodgeConjecture
