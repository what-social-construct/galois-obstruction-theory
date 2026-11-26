module

public import GaloisObstructionTheory.Hodge.Boundary.ExtensionCriterion
public import GaloisObstructionTheory.Hodge.Boundary.RelativeInertiaResidueDegree
public import GaloisObstructionTheory.Hodge.Boundary.UnramifiedResidueDegree

@[expose] public section

/-!
# Relative inertia and unramifiedness

For a finite flat Galois prime tower `Q/P/p`, the relative inertia index
on the marked sheet is one precisely when `P` is unramified. The index
is `e(P/p) * fᵢ(P/p)`, which specializes to `e(P/p)` when the residue
extension is separable.
-/

set_option autoImplicit false

namespace HodgeConjecture

open Algebra

universe u v w

variable {R S : Type u} {T : Type v}
variable [CommRing R] [CommRing S] [CommRing T]
variable [IsDomain R] [IsDomain S] [IsDomain T]
variable [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
variable [Module.Finite R T] [Module.Finite S T] [Module.Flat R T] [Module.Flat S T]
variable {G : Type w} [Group G] [Finite G] [MulSemiringAction G T] [IsGaloisGroup G R T]
variable (H : Subgroup G) [IsGaloisGroup H S T]
variable (p : Ideal R) (P : Ideal S) (Q : Ideal T)
variable [p.IsPrime] [P.IsPrime] [Q.IsPrime] [P.LiesOver p] [Q.LiesOver P]
include p

/-- The prime tower realizes unramifiedness as index one on the distinguished sheet. -/
theorem heightOneInertiaRealization_of_primeTower [Algebra.EssFiniteType R S] :
    HeightOneInertiaRealization R S G (Q.inertia G) H P := by
  have hUnramified : Algebra.IsUnramifiedAt R P ↔
      P.ramificationIdx R * residueInsepDegree p P = 1 :=
    isUnramifiedAt_iff_ramificationIdx_mul_finInsepDegree_eq_one p P
  constructor
  rw [← ramificationIdx_mul_residueInsepDegree_eq_inertiaIndexAtBaseSheet p P Q H]
  exact not_congr hUnramified

variable [Algebra.HasSeparableResidueFieldsAt R T p]

/-- The ramification index of the intermediate prime is `[I : I ∩ H]`. -/
theorem ramificationIdx_eq_relIndex_primeInertia :
    P.ramificationIdx R = H.relIndex (Q.inertia G) := by
  have : Q.LiesOver p := Ideal.LiesOver.trans Q P p
  let := Localization.AtPrime.algebraOfLiesOver p P
  let := Localization.AtPrime.algebraOfLiesOver P Q
  let := Localization.AtPrime.algebraOfLiesOver p Q
  have : Algebra.IsSeparable p.ResidueField P.ResidueField :=
    isSeparable_tower_bot_of_isSeparable p.ResidueField P.ResidueField Q.ResidueField
  have hInsep : residueInsepDegree p P = 1 := Algebra.IsSeparable.finInsepDegree_eq _ _
  simpa only [hInsep, Nat.mul_one] using
    ramificationIdx_mul_residueInsepDegree_eq_relIndex_primeInertia p P Q H

/-- The relative prime inertia index is the index on the distinguished sheet. -/
theorem ramificationIdx_eq_inertiaIndexAtBaseSheet :
    P.ramificationIdx R = CollisionFoundations.inertiaIndexAtSheet (Q.inertia G) H (baseSheet H) := by
  rw [CollisionFoundations.inertiaIndexAtSheet, baseSheet,
    MulAction.stabilizer_quotient, ramificationIdx_eq_relIndex_primeInertia H p P Q]

omit [IsGaloisGroup H S T] in
/-- For the sheet `gH`, the intermediate Galois action uses `gHg⁻¹`. -/
theorem ramificationIdx_eq_inertiaIndexAtConjugateSheet (g : G)
    [IsGaloisGroup (H.map (MulAut.conj g).toMonoidHom) S T] :
    P.ramificationIdx R =
      CollisionFoundations.inertiaIndexAtSheet (Q.inertia G) H (g • baseSheet H) := by
  rw [CollisionFoundations.inertiaIndexAtSheet, baseSheet,
    MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulAction.stabilizer_quotient]
  exact ramificationIdx_eq_relIndex_primeInertia (H.map (MulAut.conj g).toMonoidHom) p P Q

end HodgeConjecture
