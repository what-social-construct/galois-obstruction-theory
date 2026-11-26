module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public section

/-!
# Inertia and inseparable residue degree

In a finite flat Galois extension of domains, the order of the inertia
group is the ramification index times the inseparable residue degree.
The stabilizer acts on the residue field through its automorphism group,
whose order is the separable degree of the normal residue extension.
The numerical argument follows Stacks Project, Tag `09EE`.
-/

set_option autoImplicit false

namespace HodgeConjecture

open Algebra
open scoped Pointwise

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The finite inseparable degree of the canonical residue field extension at a prime. -/
noncomputable def residueInsepDegree (p : Ideal R) (Q : Ideal S)
    [p.IsPrime] [Q.IsPrime] [Q.LiesOver p] : ℕ :=
  letI := Localization.AtPrime.algebraOfLiesOver p Q
  Field.finInsepDegree p.ResidueField Q.ResidueField

variable (G : Type*) [Group G] [Finite G] [MulSemiringAction G S] [IsGaloisGroup G R S]

attribute [local instance] Ideal.Quotient.field in
/-- The absolute inertia order, including the inseparable residue factor. -/
theorem card_primeInertia_eq_ramificationIdx_mul_residueInsepDegree
    [IsDomain R] [IsDomain S] [Module.Finite R S] [Module.Flat R S]
    (p : Ideal R) (Q : Ideal S) [p.IsPrime] [Q.IsPrime] [Q.LiesOver p] :
    Nat.card (Q.inertia G) = Q.ramificationIdx R * residueInsepDegree p Q := by
  let := Localization.AtPrime.algebraOfLiesOver p Q
  -- Use the same residue field algebra and quotient towers as in Mathlib's
  -- `Ideal.card_stabilizer_eq_card_inertia_mul_finrank`.
  have hTower :
      (algebraMap (S ⧸ Q) Q.ResidueField).comp (algebraMap (R ⧸ p) (S ⧸ Q)) =
      (algebraMap p.ResidueField Q.ResidueField).comp (algebraMap (R ⧸ p) p.ResidueField) := by
    ext
    simp [← IsScalarTower.algebraMap_apply]
  let := ((algebraMap (S ⧸ Q) Q.ResidueField).comp (algebraMap (R ⧸ p) (S ⧸ Q))).toAlgebra
  have : IsScalarTower (R ⧸ p) (S ⧸ Q) Q.ResidueField := .of_algebraMap_eq' rfl
  have : IsScalarTower (R ⧸ p) p.ResidueField Q.ResidueField := .of_algebraMap_eq' hTower
  have hNormal : Normal p.ResidueField Q.ResidueField :=
    Ideal.IsFractionRing.normal G p Q p.ResidueField Q.ResidueField
  have : Module.Finite p.ResidueField Q.ResidueField := inferInstance
  have hSep := Field.finSepDegree_eq_of_adjoin_splits p.ResidueField Q.ResidueField Q.ResidueField
    (IntermediateField.adjoin_univ _ _) (fun x _ => ⟨hNormal.isIntegral x, hNormal.splits x⟩)
  have hResidueAut :
      Nat.card (Q.ResidueField ≃ₐ[p.ResidueField] Q.ResidueField) =
        Field.finSepDegree p.ResidueField Q.ResidueField :=
    (Nat.card_congr (algEquivEquivAlgHom p.ResidueField Q.ResidueField)).trans hSep.symm
  have hIndex : (Q.inertia (MulAction.stabilizer G Q)).index =
      Field.finSepDegree p.ResidueField Q.ResidueField :=
    (Nat.card_congr
      (IsFractionRing.stabilizerQuotientInertiaEquiv G p Q p.ResidueField Q.ResidueField).toEquiv).trans
      hResidueAut
  have hStabilizer : Nat.card (MulAction.stabilizer G Q) =
      Nat.card (Q.inertia G) * Field.finSepDegree p.ResidueField Q.ResidueField := by
    rw [← hIndex, ← ((Q.inertia G).subgroupOf (MulAction.stabilizer G Q)).card_mul_index,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Ideal.inertia_le_stabilizer (M := G) Q)).toEquiv,
      AddSubgroup.subgroupOf_inertia]
  have hOrbit : (p.primesOver S).ncard * Nat.card (MulAction.stabilizer G Q) = Nat.card G := by
    rw [← IsInvariant.orbit_eq_primesOver R S G p Q]
    simpa using Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G Q)
  have hDegree := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p S G
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p Q G, Ideal.inertiaDegIn_eq_inertiaDeg p Q G,
    Ideal.inertiaDeg_eq p Q, ← Field.finSepDegree_mul_finInsepDegree] at hDegree
  have hPrimes : 0 < (p.primesOver S).ncard :=
    (Set.ncard_pos (QuasiFinite.finite_primesOver p)).mpr ⟨Q, inferInstance, inferInstance⟩
  have hProduct := Nat.eq_of_mul_eq_mul_left hPrimes (hOrbit.trans hDegree.symm)
  have hSepPos : 0 < Field.finSepDegree p.ResidueField Q.ResidueField :=
    Nat.pos_of_ne_zero (NeZero.ne _)
  apply Nat.eq_of_mul_eq_mul_right hSepPos
  rw [← hStabilizer, hProduct, residueInsepDegree]
  ac_rfl

end HodgeConjecture
