module

public import GaloisObstructionTheory.Hodge.Boundary.Examples.CharacteristicTwoField
public import GaloisObstructionTheory.Hodge.Boundary.ProjectorExtension
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The characteristic-two generic projector

Evaluation at the two distinct roots gives the generic product of the
collision algebra. The original augmentation is the first projection. The
projector extension theorem then identifies its obstruction with the doubled
special fiber.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open Algebra Polynomial
open scoped Polynomial TensorProduct nonZeroDivisors

private theorem shiftedLinear_coprime {S : Type*} [CommRing S] (a : S) (t : Sˣ) :
    IsCoprime (X - C a) (X - C (a - (t : S))) := by
  refine ⟨-C (↑t⁻¹ : S), C (↑t⁻¹ : S), ?_⟩
  rw [map_sub]
  calc
    (-C (↑t⁻¹ : S)) * (X - C a) + C (↑t⁻¹ : S) * (X - (C a - C (t : S))) =
        C (↑t⁻¹ : S) * C (t : S) := by ring
    _ = 1 := by rw [← map_mul, Units.inv_mul, map_one]

private def twoRootRingEquiv {S : Type*} [CommRing S] (a : S) (t : Sˣ) :
    AdjoinRoot ((X - C a) * (X - C (a - (t : S)))) ≃+* S × S :=
  (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton
    (X - C a) (X - C (a - (t : S)))).symm).trans <|
    (Ideal.quotientMulEquivQuotientProd _ _
      ((Ideal.isCoprime_span_singleton_iff _ _).mpr (shiftedLinear_coprime a t))).trans <|
      RingEquiv.prodCongr (quotientSpanXSubCAlgEquiv a).toRingEquiv
        (quotientSpanXSubCAlgEquiv (a - (t : S))).toRingEquiv

private theorem twoRootRingEquiv_mk {S : Type*} [CommRing S] (a : S) (t : Sˣ) (p : S[X]) :
    twoRootRingEquiv a t (AdjoinRoot.mk _ p) = (p.eval a, p.eval (a - (t : S))) := by
  let h := (Ideal.isCoprime_span_singleton_iff _ _).mpr (shiftedLinear_coprime a t)
  apply Prod.ext
  · change (quotientSpanXSubCAlgEquiv a)
      (Ideal.quotientMulEquivQuotientProd _ _ h (Ideal.Quotient.mk _ p)).1 = _
    rw [Ideal.quotientMulEquivQuotientProd_fst, Ideal.Quotient.factor_mk,
      quotientSpanXSubCAlgEquiv_mk]
  · change (quotientSpanXSubCAlgEquiv (a - (t : S)))
      (Ideal.quotientMulEquivQuotientProd _ _ h (Ideal.Quotient.mk _ p)).2 = _
    rw [Ideal.quotientMulEquivQuotientProd_snd, Ideal.Quotient.factor_mk,
      quotientSpanXSubCAlgEquiv_mk]

private def twoRootAlgEquiv {S : Type*} [CommRing S] (a : S) (t : Sˣ) :
    AdjoinRoot ((X - C a) * (X - C (a - (t : S)))) ≃ₐ[S] S × S :=
  AlgEquiv.ofRingEquiv (f := twoRootRingEquiv a t) fun s => by
    rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, twoRootRingEquiv_mk, eval_C, eval_C]
    rfl

section BaseChange

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (f : R[X])

private abbrev rawBaseChangePoly : (S ⊗[R] R)[X] :=
  f.map (Algebra.TensorProduct.includeRight : R →ₐ[R] S ⊗[R] R).toRingHom

private theorem rawBaseChangePoly_map :
    (rawBaseChangePoly (S := S) f).map (Algebra.TensorProduct.rid R S S).toRingHom =
      f.map (algebraMap R S) := by
  rw [rawBaseChangePoly, Polynomial.map_map]
  apply congrArg f.map
  apply RingHom.ext
  intro a
  change (Algebra.TensorProduct.rid R S S) ((1 : S) ⊗ₜ[R] a) = algebraMap R S a
  simp [Algebra.TensorProduct.rid_tmul, Algebra.smul_def]

private def baseChangeRootEquiv :
    AdjoinRoot f ⊗[R] S ≃ₐ[R] AdjoinRoot (f.map (algebraMap R S)) :=
  (Algebra.TensorProduct.comm R (AdjoinRoot f) S).trans
    (((AdjoinRoot.tensorAlgEquiv (R := R) (S := R) (T := S) f
      (rawBaseChangePoly (S := S) f) rfl).trans
      (AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid R S S) _ _
        (Associated.of_eq (rawBaseChangePoly_map (S := S) f)))).restrictScalars R)

private theorem baseChangeRootEquiv_mk (p : R[X]) :
    baseChangeRootEquiv (S := S) f (AdjoinRoot.mk f p ⊗ₜ[R] 1) =
      AdjoinRoot.mk (f.map (algebraMap R S)) (p.map (algebraMap R S)) := by
  let lhs := (baseChangeRootEquiv (S := S) f).toRingHom.comp
    ((Algebra.TensorProduct.includeLeft : AdjoinRoot f →ₐ[R] AdjoinRoot f ⊗[R] S).toRingHom.comp
      (AdjoinRoot.mk f))
  let rhs := (AdjoinRoot.mk (f.map (algebraMap R S))).comp (Polynomial.mapRingHom (algebraMap R S))
  have heq : lhs = rhs := by
    ext a
    · simp [lhs, rhs, baseChangeRootEquiv, AdjoinRoot.mk_C]
      rw [Algebra.smul_def, mul_one]
    · simp [lhs, rhs, baseChangeRootEquiv, AdjoinRoot.mk_X]
  exact DFunLike.congr_fun heq p

end BaseChange

namespace HodgeConjecture.CharacteristicTwo

variable (k : Type*) [Field k]

/-- The given model after inverting nonzero polynomials in the base. -/
abbrev GenericModel := Model k ⊗[k[X]] FractionRing k[X]

/-- The localized model is the field obtained by adjoining a root over the fraction field. -/
theorem genericModel_isField : IsField (GenericModel k) :=
  (baseChangeRootEquiv (S := FractionRing k[X]) (basePoly k)).toMulEquiv.isField
    (genericAdjoinRoot_isField k)

/-- The collision algebra after the same base localization. -/
abbrev GenericCollision := Collision k ⊗[Model k] GenericModel k

/-- The localization map from the integral collision to its generic fiber. -/
def genericCollisionMap : Collision k →+* GenericCollision k :=
  (Algebra.TensorProduct.includeLeft : Collision k →ₐ[Model k] GenericCollision k).toRingHom

instance : IsLocalization (algebraMapSubmonoid (Collision k) (k[X])⁰) (GenericCollision k) := by
  rw [← Algebra.algebraMapSubmonoid_map_map (A := Model k)]
  infer_instance

private def genericParameterUnit : (GenericModel k)ˣ :=
  (IsLocalization.map_units_map_submonoid (Model k) (GenericModel k)
    (⟨X, mem_nonZeroDivisors_iff_ne_zero.mpr X_ne_zero⟩ : (k[X])⁰)).unit

@[simp] private theorem genericParameterUnit_val :
    (genericParameterUnit k : GenericModel k) = algebraMap (Model k) (GenericModel k) (parameter k) :=
  IsUnit.unit_spec _

private def genericRoot : GenericModel k := algebraMap (Model k) (GenericModel k) (root k)

private def genericCollisionPoly : (GenericModel k)[X] :=
  (collisionPoly k).map (algebraMap (Model k) (GenericModel k))

private def genericPresentation : GenericCollision k ≃ₐ[Model k] AdjoinRoot (genericCollisionPoly k) :=
  (Algebra.TensorProduct.congr (collisionEquiv k)
    (AlgEquiv.refl : GenericModel k ≃ₐ[Model k] GenericModel k)).trans
      (baseChangeRootEquiv (S := GenericModel k) (collisionPoly k))

private theorem genericPresentation_map (p : (Model k)[X]) :
    genericPresentation k (genericCollisionMap k (presentationMap k p)) =
      AdjoinRoot.mk (genericCollisionPoly k) (p.map (algebraMap (Model k) (GenericModel k))) := by
  change baseChangeRootEquiv (S := GenericModel k) (collisionPoly k)
    (Algebra.TensorProduct.map (collisionEquiv k).toAlgHom
      (AlgHom.id (Model k) (GenericModel k)) (presentationMap k p ⊗ₜ[Model k] 1)) = _
  rw [Algebra.TensorProduct.map_tmul]
  have hp : collisionEquiv k (presentationMap k p) = AdjoinRoot.mk (collisionPoly k) p :=
    (collisionEquiv k).apply_symm_apply _
  change baseChangeRootEquiv (S := GenericModel k) (collisionPoly k)
    (collisionEquiv k (presentationMap k p) ⊗ₜ[Model k] (1 : GenericModel k)) = _
  rw [hp]
  exact baseChangeRootEquiv_mk (S := GenericModel k) (collisionPoly k) p

variable [CharP k 2]

private theorem genericCollisionPoly_factor : genericCollisionPoly k =
    (X - C (genericRoot k)) * (X - C (genericRoot k - (genericParameterUnit k : GenericModel k))) := by
  rw [genericCollisionPoly, collisionPoly_factor]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, genericParameterUnit_val, genericRoot, map_sub]
  congr 1
  ring

private def genericPolynomialSplit :
    AdjoinRoot (genericCollisionPoly k) ≃ₐ[GenericModel k] GenericModel k × GenericModel k :=
  (AdjoinRoot.algEquivOfEq (GenericModel k) _ _ (genericCollisionPoly_factor k)).trans
    (twoRootAlgEquiv (genericRoot k) (genericParameterUnit k))

private theorem genericPolynomialSplit_mk (p : (GenericModel k)[X]) :
    genericPolynomialSplit k (AdjoinRoot.mk (genericCollisionPoly k) p) =
      (p.eval (genericRoot k), p.eval (genericRoot k - (genericParameterUnit k : GenericModel k))) := by
  let f := AdjoinRoot.algEquivOfEq (GenericModel k) _ _ (genericCollisionPoly_factor k)
  have hm : f (AdjoinRoot.mk (genericCollisionPoly k) p) = AdjoinRoot.mk _ p := by
    calc
      _ = f (aeval (AdjoinRoot.root (genericCollisionPoly k)) p) := by rw [AdjoinRoot.aeval_eq]
      _ = aeval (f (AdjoinRoot.root (genericCollisionPoly k))) p := (aeval_algHom_apply f _ p).symm
      _ = _ := by
        rw [show f (AdjoinRoot.root (genericCollisionPoly k)) = AdjoinRoot.root _ from
          AdjoinRoot.algEquivOfEq_root (R := GenericModel k) _ _ _]
        exact AdjoinRoot.aeval_eq p
  change twoRootRingEquiv (genericRoot k) (genericParameterUnit k)
    (f (AdjoinRoot.mk (genericCollisionPoly k) p)) = _
  rw [hm, twoRootRingEquiv_mk]

/-- The generic collision splits by evaluation at the two distinct roots. -/
@[no_expose]
def genericSplit : GenericCollision k ≃ₐ[k[X]] GenericModel k × GenericModel k :=
  ((genericPresentation k).trans
    ((genericPolynomialSplit k).restrictScalars (Model k))).restrictScalars k[X]

private theorem genericSplit_presentationMap (p : (Model k)[X]) :
    genericSplit k (genericCollisionMap k (presentationMap k p)) =
      ((p.map (algebraMap (Model k) (GenericModel k))).eval (genericRoot k),
       (p.map (algebraMap (Model k) (GenericModel k))).eval
         (genericRoot k - (genericParameterUnit k : GenericModel k))) := by
  change genericPolynomialSplit k (genericPresentation k _) = _
  rw [genericPresentation_map, genericPolynomialSplit_mk]

/-- The first generic factor restricts to the original collision augmentation. -/
theorem genericSplit_fst_algebraMap (c : Collision k) :
    (genericSplit k (genericCollisionMap k c)).1 =
      algebraMap (Model k) (GenericModel k) (collisionMultiplication k[X] (Model k) c) := by
  obtain ⟨p, rfl⟩ := presentationMap_surjective k c
  rw [genericSplit_presentationMap]
  change (p.map (algebraMap (Model k) (GenericModel k))).eval (genericRoot k) =
    algebraMap (Model k) (GenericModel k)
      (((collisionMultiplication k[X] (Model k)).toRingHom.comp (presentationMap k)) p)
  rw [diagonal_comp_presentationMap k, genericRoot, eval_map_apply]
  rfl

/-- The compatible generic projector model for the characteristic-two collision. -/
def genericProjector : GenericProjectorModel (collisionMultiplication k[X] (Model k))
    (GenericCollision k) (GenericModel k) (GenericModel k) where
  split := genericSplit k
  fst_algebraMap := genericSplit_fst_algebraMap k

/-- Clearing the base parameter in the diagonal projector gives `y - x + t`. -/
theorem genericProjector_mul_parameter :
    (genericProjector k).idempotent * genericCollisionMap k (presentationMap k (C (parameter k))) =
      genericCollisionMap k (presentationMap k (X - C (root k) + C (parameter k))) := by
  apply (genericSplit k).injective
  rw [map_mul, show genericSplit k (genericProjector k).idempotent = (1, 0) from
    (genericProjector k).split_idempotent]
  rw [genericSplit_presentationMap k, genericSplit_presentationMap k]
  apply Prod.ext
  · simp [genericRoot]
  · simp only [Prod.snd_mul, zero_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, eval_add, eval_sub, eval_X, eval_C, genericRoot, genericParameterUnit_val]
    ring

/-- The splitting obstruction of the generic projector is the special fiber `(t = 0)`. -/
@[no_expose]
def splittingObstructionEquivSpecialFiber :
    (genericProjector k).SplittingObstruction ≃ₗ[k[X]]
      (Model k ⧸ Ideal.span {parameter k}) := by
  letI : Module.Free k[X] (Model k) := (basePoly_monic k).free_adjoinRoot
  letI : Module.Free k[X] (Collision k) :=
    inferInstanceAs (Module.Free k[X] (Model k ⊗[k[X]] Model k))
  exact ((genericProjector k).splittingObstructionEquivDifferent
    (collisionMultiplication_surjective k[X] (Model k))).trans
      (Ideal.quotientEquivAlgOfEq k[X] (collisionNoetherDifferentIdeal_eq_parameter k)).toLinearEquiv

/-- The obstruction has the underlying type of the doubled special fiber. -/
def splittingObstructionEquivDoubledPoint :
    (genericProjector k).SplittingObstruction ≃ AdjoinRoot ((X : k[X]) ^ 2) :=
  (splittingObstructionEquivSpecialFiber k).toEquiv.trans (specialFiberEquiv k).toEquiv

/-- The generic projector has nonzero splitting obstruction on the integral model. -/
theorem splittingObstruction_nontrivial : Nontrivial (genericProjector k).SplittingObstruction := by
  let _ : Nontrivial (AdjoinRoot ((X : k[X]) ^ 2)) := AdjoinRoot.nontrivial _ (by simp)
  exact (splittingObstructionEquivDoubledPoint k).nontrivial

end HodgeConjecture.CharacteristicTwo
