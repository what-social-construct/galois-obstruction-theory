module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.RamificationInertia.Ramification

@[expose] public section

/-!
# Unramifiedness at a selected prime

For `P` lying over `p`, the local unramified criterion compares the extended
maximal ideal and the residue extension at this pair of primes. With the
residue algebra induced by the canonical map between the prime localizations,
this criterion is the numerical equality `e(P/p) * fᵢ(P/p) = 1`.
The local criterion is Stacks Project, Tags `024M` and `039G`.
-/

set_option autoImplicit false

namespace HodgeConjecture

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [Algebra.EssFiniteType R S] (p : Ideal R) (P : Ideal S)
variable [p.IsPrime] [P.IsPrime] [P.LiesOver p]

/-- Unramifiedness at `P` is equivalent to the product of its ramification
index and its residue inseparable degree being one. The residue algebra
uses `Localization.AtPrime.algebraOfLiesOver p P`. -/
theorem isUnramifiedAt_iff_ramificationIdx_mul_finInsepDegree_eq_one :
    letI := Localization.AtPrime.algebraOfLiesOver p P
    Algebra.IsUnramifiedAt R P ↔
      P.ramificationIdx R * Field.finInsepDegree p.ResidueField P.ResidueField = 1 := by
  let := Localization.AtPrime.algebraOfLiesOver p P
  have hIndex : P.ramificationIdx R = 1 ↔
      p.map (algebraMap R (Localization.AtPrime P)) = IsLocalRing.maximalIdeal _ := by
    rw [Ideal.ramificationIdx_eq p P, ENat.toNat_eq_iff_eq_natCast, Nat.cast_one,
      Module.length_eq_one_iff, isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def,
      IsLocalRing.isMaximal_iff]
  rw [Algebra.isUnramifiedAt_iff_map_eq R p P, ← hIndex,
    isSeparable_iff_finInsepDegree_eq_one]
  exact ⟨fun ⟨hf, he⟩ => by rw [hf, he, Nat.mul_one],
    fun h => ⟨Nat.eq_one_of_mul_eq_one_left h, Nat.eq_one_of_mul_eq_one_right h⟩⟩

end HodgeConjecture
