module

public import GaloisObstructionTheory.Hodge.Boundary.InertiaResidueDegree
public import GaloisObstructionTheory.Hodge.Boundary.Sheets.InertiaSaturation
public import Mathlib.FieldTheory.PurelyInseparable.Tower

@[expose] public section

/-!
# Relative inertia and inseparable residue degree

For a tower of primes `Q/P/p`, the image of the upper inertia group is the
intersection of the full inertia group with the intermediate Galois subgroup. The
absolute inertia orders and the two tower laws give the relative orbit
size `e(P/p) [κ(P) : κ(p)]ᵢ`, including when the residue extension is inseparable.
See the Stacks Project, Tags `0BRL` and `09HK`, for the tower laws.
-/

set_option autoImplicit false

namespace HodgeConjecture

open Algebra

universe u v w

variable {R S : Type u} {T : Type v}
variable [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
variable (p : Ideal R) (P : Ideal S) (Q : Ideal T)
variable [p.IsPrime] [P.IsPrime] [Q.IsPrime] [P.LiesOver p] [Q.LiesOver P]

/-- Inseparable residue degrees multiply along the specified prime tower. -/
theorem residueInsepDegree_tower [Algebra.IsIntegral R S] :
    letI : Q.LiesOver p := Ideal.LiesOver.trans Q P p
    residueInsepDegree p P * residueInsepDegree P Q = residueInsepDegree p Q := by
  let : Q.LiesOver p := Ideal.LiesOver.trans Q P p
  let := Localization.AtPrime.algebraOfLiesOver p P
  let := Localization.AtPrime.algebraOfLiesOver P Q
  let := Localization.AtPrime.algebraOfLiesOver p Q
  exact Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic
    p.ResidueField P.ResidueField Q.ResidueField

variable [IsDomain R] [IsDomain S] [IsDomain T]
variable [Module.Finite R T] [Module.Finite S T] [Module.Flat R T] [Module.Flat S T]
variable {G : Type w} [Group G] [Finite G] [MulSemiringAction G T] [IsGaloisGroup G R T]
variable (H : Subgroup G) [IsGaloisGroup H S T]

/-- The relative prime inertia index counts ramification and inseparability. -/
theorem ramificationIdx_mul_residueInsepDegree_eq_relIndex_primeInertia :
    P.ramificationIdx R * residueInsepDegree p P = H.relIndex (Q.inertia G) := by
  have : Q.LiesOver p := Ideal.LiesOver.trans Q P p
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.tower_bot T
  have hLower := card_primeInertia_eq_ramificationIdx_mul_residueInsepDegree G p Q
  have hUpper := card_primeInertia_eq_ramificationIdx_mul_residueInsepDegree H P Q
  have hCard : Nat.card (Q.inertia H) = Nat.card (H ⊓ Q.inertia G : Subgroup G) := by
    calc
      Nat.card (Q.inertia H) = Nat.card ((Q.inertia H).map H.subtype) :=
        Nat.card_congr ((Q.inertia H).equivMapOfInjective H.subtype H.subtype_injective).toEquiv
      _ = Nat.card (H ⊓ Q.inertia G : Subgroup G) := by
        change Nat.card ((Q.toAddSubgroup.inertia H).map H.subtype) =
          Nat.card (H ⊓ Q.toAddSubgroup.inertia G : Subgroup G)
        rw [AddSubgroup.inertia_map_subtype, inf_comm]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(H ⊓ Q.inertia G)))
  calc
    (P.ramificationIdx R * residueInsepDegree p P) * Nat.card (H ⊓ Q.inertia G : Subgroup G) =
        Q.ramificationIdx R * residueInsepDegree p Q := by
      rw [← hCard, hUpper, Ideal.ramificationIdx_tower (R := R) P Q,
        ← residueInsepDegree_tower p P Q]
      ac_rfl
    _ = Nat.card (Q.inertia G) := hLower.symm
    _ = H.relIndex (Q.inertia G) * Nat.card (H ⊓ Q.inertia G : Subgroup G) :=
      (Subgroup.relIndex_mul_card H (Q.inertia G)).symm

/-- The relative inertia index is the orbit size of the marked sheet. -/
theorem ramificationIdx_mul_residueInsepDegree_eq_inertiaIndexAtBaseSheet :
    P.ramificationIdx R * residueInsepDegree p P =
      CollisionFoundations.inertiaIndexAtSheet (Q.inertia G) H (baseSheet H) := by
  rw [CollisionFoundations.inertiaIndexAtSheet, baseSheet,
    MulAction.stabilizer_quotient,
    ramificationIdx_mul_residueInsepDegree_eq_relIndex_primeInertia p P Q H]

omit [IsGaloisGroup H S T] in
/-- For the sheet `gH`, take the middle ring fixed by `gHg⁻¹` and the
selected prime beneath `Q` in that ring. -/
theorem ramificationIdx_mul_residueInsepDegree_eq_inertiaIndexAtConjugateSheet (g : G)
    [IsGaloisGroup (H.map (MulAut.conj g).toMonoidHom) S T] :
    P.ramificationIdx R * residueInsepDegree p P =
      CollisionFoundations.inertiaIndexAtSheet (Q.inertia G) H (g • baseSheet H) := by
  rw [CollisionFoundations.inertiaIndexAtSheet, baseSheet,
    MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulAction.stabilizer_quotient]
  exact ramificationIdx_mul_residueInsepDegree_eq_relIndex_primeInertia p P Q
    (H.map (MulAut.conj g).toMonoidHom)

end HodgeConjecture
