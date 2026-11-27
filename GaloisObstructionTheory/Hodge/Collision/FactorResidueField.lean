module

public import GaloisObstructionTheory.Hodge.Collision.ArtinianResidueProduct
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Residue fields of field factors

The kernel of a surjection onto a field defines a closed point of the
spectrum. The scheme residue field at this point identifies with the
given factor, carrying the affine evaluation map to the surjection.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry

noncomputable section

universe u v w

variable {A : Type u} {F : Type v} [CommRing A] [Field F]

/-- The point defined by the kernel of a map to a field. -/
def fieldFactorPoint (q : A →+* F) : Spec (CommRingCat.of A) :=
  ⟨RingHom.ker q, RingHom.ker_isPrime q⟩

@[simp] theorem fieldFactorPoint_asIdeal (q : A →+* F) :
    (fieldFactorPoint q).asIdeal = RingHom.ker q := rfl

/-- The sole point of the spectrum of the field maps to the kernel point. -/
theorem comap_eq_fieldFactorPoint (q : A →+* F) (y : PrimeSpectrum F) :
    PrimeSpectrum.comap q y = fieldFactorPoint q := by
  rw [Subsingleton.elim y (⊥ : PrimeSpectrum F)]
  rfl

/-- At a surjective field factor the scheme residue field identifies with that field. -/
def fieldFactorResidueEquiv (q : A →+* F) (hq : Function.Surjective q) :
    (Spec (CommRingCat.of A)).residueField (fieldFactorPoint q) ≃+* F := by
  let x := fieldFactorPoint q
  let : x.asIdeal.IsMaximal := RingHom.ker_isMaximal_of_surjective q hq
  exact (affineQuotientResidueEquiv A x).symm.trans (RingHom.quotientKerEquivOfSurjective hq)

/-- Under the residue-field identification, affine evaluation is the original field map. -/
@[simp] theorem fieldFactorResidueEquiv_evaluation (q : A →+* F) (hq : Function.Surjective q)
    (a : A) :
    fieldFactorResidueEquiv q hq (affineResidueEvaluation A (fieldFactorPoint q) a) = q a := by
  let x := fieldFactorPoint q
  let : x.asIdeal.IsMaximal := RingHom.ker_isMaximal_of_surjective q hq
  apply (fieldFactorResidueEquiv q hq).symm.injective
  rw [RingEquiv.symm_apply_apply]
  change _ = affineQuotientResidueEquiv A x ((RingHom.quotientKerEquivOfSurjective hq).symm (q a))
  rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
  exact (affineQuotientResidueEquiv_mk A x a).symm

variable {R : Type w} [CommRing R] [Algebra R A] [Algebra R F]

attribute [local instance] affineResidueAlgebra

/-- A surjective algebra factor identifies its field with the residue field over the base. -/
def fieldFactorResidueAlgEquiv (q : A →ₐ[R] F) (hq : Function.Surjective q) :
    (Spec (CommRingCat.of A)).residueField (fieldFactorPoint q.toRingHom) ≃ₐ[R] F :=
  { fieldFactorResidueEquiv q.toRingHom hq with
    commutes' r := (fieldFactorResidueEquiv_evaluation q.toRingHom hq (algebraMap R A r)).trans
      (q.commutes r) }

@[simp] theorem fieldFactorResidueAlgEquiv_evaluation (q : A →ₐ[R] F)
    (hq : Function.Surjective q) (a : A) :
    fieldFactorResidueAlgEquiv q hq (affineResidueEvaluation A (fieldFactorPoint q.toRingHom) a)
      = q a :=
  fieldFactorResidueEquiv_evaluation q.toRingHom hq a

end

end HodgeConjecture
