module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

/-!
# Evaluation in the residue fields of a reduced Artinian ring

Evaluation of an affine global section at a scheme point gives its image in
the residue field. For a reduced Artinian ring, the product of these maps is
an isomorphism. The factors are indexed by the points of the affine scheme.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u v

variable (A : Type u) [CommRing A]

local notation "X" => Spec (CommRingCat.of A)

/-- Affine global sections evaluated at the scheme point `x`. -/
def affineResidueEvaluation (x : X) : A →+* (X).residueField x :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ (X).Γevaluation x).hom

/-- The affine chart identifies evaluation with the map to the ideal's residue field. -/
theorem affineResidueEvaluation_apply (x : X) (a : A) :
    affineResidueEvaluation A x a =
      (Scheme.Spec.residueFieldIso (.of A) x).inv (algebraMap A x.asIdeal.ResidueField a) := by
  exact congrArg (fun f : CommRingCat.of A ⟶ (X).residueField x ↦ f a)
    (Scheme.Spec.algebraMap_residueFieldIso_inv (.of A) x).symm

@[simp] theorem affineResidueEvaluation_eq_zero_iff (x : X) (a : A) :
    affineResidueEvaluation A x a = 0 ↔ a ∈ x.asIdeal := by
  rw [affineResidueEvaluation_apply]
  change (Scheme.Spec.residueFieldIso (.of A) x).commRingCatIsoToRingEquiv.symm
    (algebraMap A x.asIdeal.ResidueField a) = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff]
  exact Ideal.algebraMap_residueField_eq_zero

/-- The ideal of the scheme point is the kernel of evaluation. -/
theorem ker_affineResidueEvaluation (x : X) :
    RingHom.ker (affineResidueEvaluation A x) = x.asIdeal :=
  Ideal.ext (fun a ↦ affineResidueEvaluation_eq_zero_iff A x a)

/-- Scalars act on a scheme residue field through affine evaluation. -/
@[instance_reducible] def affineResidueAlgebra (R : Type v) [CommRing R] [Algebra R A] (x : X) :
    Algebra R ((X).residueField x) :=
  ((affineResidueEvaluation A x).comp (algebraMap R A)).toAlgebra

/-- For a closed point, its maximal-ideal quotient is the scheme residue field. -/
def affineQuotientResidueEquiv (x : X) [x.asIdeal.IsMaximal] :
    (A ⧸ x.asIdeal) ≃+* (X).residueField x :=
  (RingEquiv.ofBijective _ x.asIdeal.bijective_algebraMap_quotient_residueField).trans
    (Scheme.Spec.residueFieldIso (.of A) x).commRingCatIsoToRingEquiv.symm

@[simp] theorem affineQuotientResidueEquiv_mk (x : X) [x.asIdeal.IsMaximal] (a : A) :
    affineQuotientResidueEquiv A x (Ideal.Quotient.mk _ a) = affineResidueEvaluation A x a :=
  (affineResidueEvaluation_apply A x a).symm

variable [IsArtinianRing A] [_root_.IsReduced A]

/-- The product of all scheme residue-field evaluations of a reduced Artinian ring. -/
def artinianResidueProductEquiv : A ≃+* ((x : X) → (X).residueField x) :=
  (IsArtinianRing.equivPi A).toRingEquiv.trans
    ((RingEquiv.piCongrLeft' (fun m : MaximalSpectrum A ↦ A ⧸ m.asIdeal)
      IsArtinianRing.primeSpectrumEquivMaximalSpectrum.symm).trans
      (RingEquiv.piCongrRight (fun x ↦ affineQuotientResidueEquiv A x)))

@[simp] theorem artinianResidueProductEquiv_apply (a : A) (x : X) :
    artinianResidueProductEquiv A a x = affineResidueEvaluation A x a :=
  (affineResidueEvaluation_apply A x a).symm

attribute [local instance] affineResidueAlgebra

/-- The residue product preserves scalars when each residue field carries its evaluation action. -/
def artinianResidueProductAlgEquiv (R : Type v) [CommRing R] [Algebra R A] :
    A ≃ₐ[R] ((x : X) → (X).residueField x) :=
  { artinianResidueProductEquiv A with
    commutes' r := funext fun x ↦ artinianResidueProductEquiv_apply A (algebraMap R A r) x }

@[simp] theorem artinianResidueProductAlgEquiv_toRingEquiv (R : Type v) [CommRing R] [Algebra R A] :
    (artinianResidueProductAlgEquiv A R).toRingEquiv = artinianResidueProductEquiv A := rfl

end

end HodgeConjecture
