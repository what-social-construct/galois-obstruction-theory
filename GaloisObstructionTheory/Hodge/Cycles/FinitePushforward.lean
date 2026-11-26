module

public import GaloisObstructionTheory.Hodge.Cycles.PointSupport
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

@[expose] public section

/-!
# Finite cycle pushforward by residue degree

The image of each integral support is the reduced closure of its image
point. Its coefficient is weighted by the degree of the actual residue
field extension.
-/

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u v

/-- Degrees of actual residue-field maps multiply in a tower. -/
theorem residueDegree_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).residueDegree x = f.residueDegree x * g.residueDegree (f.base x) := by
  let : Algebra (Y.residueField (f.base x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  let : Algebra (Z.residueField (g.base (f.base x))) (Y.residueField (f.base x)) :=
    (g.residueFieldMap (f.base x)).hom.toAlgebra
  let : Algebra (Z.residueField (g.base (f.base x))) (X.residueField x) :=
    ((f ≫ g).residueFieldMap x).hom.toAlgebra
  let : IsScalarTower (Z.residueField (g.base (f.base x)))
      (Y.residueField (f.base x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq'
      (congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f g x))
  exact (Module.finrank_mul_finrank
    (Z.residueField (g.base (f.base x))) (Y.residueField (f.base x))
    (X.residueField x)).symm.trans (Nat.mul_comm _ _)

/-- An open immersion induces degree one on residue fields. -/
theorem residueDegree_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) : f.residueDegree x = 1 := by
  let : Algebra (Y.residueField (f.base x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    (asIso (f.residueFieldMap x)).commRingCatIsoToRingEquiv.bijective

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable (R : Type v) [CommSemiring R]

/-- Finite pushforward on integral supports with the residue degree as weight. -/
def finitePushforward [IsFinite f] : Cycles X R →ₗ[R] Cycles Y R :=
  Finsupp.linearCombination R fun W ↦
    f.residueDegree (ambientGenericPoint W) •
      fundamentalCycle R (pointSupport Y (f.base (ambientGenericPoint W)))

variable [IsFinite f]

@[simp]
theorem finitePushforward_single (W : IntegralClosedSubscheme X) (r : R) :
    finitePushforward f R (Finsupp.single W r) =
      r • (f.residueDegree (ambientGenericPoint W) •
        fundamentalCycle R (pointSupport Y (f.base (ambientGenericPoint W)))) :=
  Finsupp.linearCombination_single _ _ _

@[simp]
theorem finitePushforward_fundamentalCycle_point (x : X) :
    finitePushforward f R (fundamentalCycle R (pointSupport X x)) =
      f.residueDegree x • fundamentalCycle R (pointSupport Y (f.base x)) := by
  simp only [fundamentalCycle, finitePushforward_single, ambientGenericPoint_pointSupport,
    one_smul]

/-- At a target point, pushforward sums the weighted coefficients over
its actual point fiber. -/
theorem finitePushforward_apply_pointSupport (c : Cycles X R) (y : Y) :
    finitePushforward f R c (pointSupport Y y) =
      ∑ᶠ x : {x : X // f.base x = y},
        (f.residueDegree x.val : R) * c (pointSupport X x.val) := by
  classical
  let : Finite {x : X // f.base x = y} := (f.finite_preimage_singleton y).to_subtype
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp only [map_add, Finsupp.add_apply, mul_add, hc, hd]
    exact (finsum_add_distrib (Set.toFinite _) (Set.toFinite _)).symm
  | single W r =>
    rw [finitePushforward_single]
    by_cases h : f.base (ambientGenericPoint W) = y
    · let x₀ : {x : X // f.base x = y} := ⟨ambientGenericPoint W, h⟩
      rw [finsum_eq_single _ x₀]
      · simp [x₀, h, fundamentalCycle, pointSupport_ambientGenericPoint, nsmul_eq_mul, mul_comm]
      · intro x hx
        have hn : pointSupport X x.val ≠ W := by
          intro he
          apply hx
          apply Subtype.ext
          simpa using congrArg ambientGenericPoint he
        simp [Ne.symm hn]
    · have himage : pointSupport Y (f.base (ambientGenericPoint W)) ≠ pointSupport Y y := by
        intro he
        exact h (by simpa using congrArg ambientGenericPoint he)
      have hz : ∀ x : {x : X // f.base x = y},
          (f.residueDegree x.val : R) * Finsupp.single W r (pointSupport X x.val) = 0 := by
        intro x
        have hn : pointSupport X x.val ≠ W := by
          intro he
          apply h
          have he' : x.val = ambientGenericPoint W := by
            simpa using congrArg ambientGenericPoint he
          rw [← he']
          exact x.property
        simp [Ne.symm hn]
      rw [finsum_eq_zero_of_forall_eq_zero hz]
      simp [fundamentalCycle, himage]

end

end HodgeConjecture.SchemeCycles
