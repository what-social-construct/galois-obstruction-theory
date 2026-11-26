module

public import GaloisObstructionTheory.Jacobian.General.Galois.EquivariantEvaluation
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-!
# Orbit classes of sheets and pairs of sheets

With a marked embedding into a normal extension, the sheets are the left
cosets of its fixing subgroup. The diagonal action on pairs has orbits
indexed by double cosets of the same subgroup.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

open scoped CollisionIdeals

variable (K L N : Type*) [Field K] [Field L] [Field N] [Algebra K L] [Algebra K N]

local notation "G" => (N ≃ₐ[K] N)
local notation "Σ" => (L →ₐ[K] N)

variable (ι : L →ₐ[K] N)

local notation "H" => ((IntermediateField.fixingSubgroup (AlgHom.fieldRange ι)) : Subgroup G)

private theorem mem_markedFixingSubgroup_iff (g : G) : g ∈ H ↔ g • ι = ι := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    apply AlgHom.ext
    intro x
    exact h (ι x) ⟨x, rfl⟩
  · intro h y hy
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.mp hy
    exact AlgHom.congr_fun h x

/-- The stabilizer of the marked sheet is the subgroup fixing its image. -/
theorem galoisEmbeddingStabilizer_eq : MulAction.stabilizer G ι = H := by
  ext g
  exact (mem_markedFixingSubgroup_iff K L N ι g).symm

/-- A pair with first sheet the marked embedding has stabilizer the
intersection of its two sheet stabilizers. -/
theorem galoisPairStabilizer_eq (g : G) :
    MulAction.stabilizer G (ι, g • ι) = H ⊓ (H).map (MulAut.conj g).toMonoidHom := by
  have hPair : MulAction.stabilizer G (ι, g • ι) =
      MulAction.stabilizer G ι ⊓ MulAction.stabilizer G (g • ι) := by
    ext h
    change (h • ι, h • (g • ι)) = (ι, g • ι) ↔ h • ι = ι ∧ h • (g • ι) = g • ι
    exact Prod.ext_iff
  rw [hPair, MulAction.stabilizer_smul_eq_stabilizer_map_conj, galoisEmbeddingStabilizer_eq]

variable [Normal K N]

/-- Every sheet is obtained by postcomposing the marked embedding with an
automorphism of the normal extension. -/
theorem galoisEmbedding_smul_surjective : Function.Surjective (fun g : G => (g • ι : Σ)) := by
  intro j
  let : Algebra L N := ι.toRingHom.toAlgebra
  let : IsScalarTower K L N := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  let f : N →ₐ[K] N := j.liftNormal N
  let g : G := AlgEquiv.ofBijective f (AlgHom.normal_bijective K N N f)
  refine ⟨g, AlgHom.ext ?_⟩
  intro x
  change f (algebraMap L N x) = algebraMap N N (j x)
  exact j.liftNormal_commutes N x

/-- The left coset of `g` corresponds to the sheet obtained by postcomposing
the marked embedding with `g`. -/
def galoisSheetCosetEquiv : G ⧸ H ≃ Σ :=
  let changeSubgroup := Subgroup.quotientEquivOfEq (galoisEmbeddingStabilizer_eq K L N ι).symm
  changeSubgroup.trans <|
    Equiv.ofBijective (MulAction.ofQuotientStabilizer G ι) ⟨
      MulAction.injective_ofQuotientStabilizer G ι,
      fun j => by
        obtain ⟨g, rfl⟩ := galoisEmbedding_smul_surjective K L N ι j
        exact ⟨QuotientGroup.mk g, rfl⟩⟩

@[simp]
theorem galoisSheetCosetEquiv_mk (g : G) :
    galoisSheetCosetEquiv K L N ι (QuotientGroup.mk g) = g • ι := rfl

@[simp]
theorem galoisSheetCosetEquiv_smul (g : G) (q : G ⧸ H) :
    galoisSheetCosetEquiv K L N ι (g • q) = g • galoisSheetCosetEquiv K L N ι q := by
  induction q using QuotientGroup.induction_on with
  | _ a =>
    change (g * a) • ι = g • (a • ι)
    exact mul_smul g a ι

omit [Normal K N] in
/-- Two pairs with first sheet the marked embedding lie in the same orbit
exactly when their second sheets are indexed by the same double coset. -/
theorem doubleCoset_rel_iff_pair_orbit (a b : G) :
    DoubleCoset.setoid (H : Set G) (H : Set G) a b ↔
      MulAction.orbitRel G (Σ × Σ) (ι, a • ι) (ι, b • ι) := by
  rw [DoubleCoset.rel_iff, Setoid.comm' (MulAction.orbitRel G (Σ × Σ)),
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    refine ⟨h, Prod.ext ((mem_markedFixingSubgroup_iff K L N ι h).mp hh) ?_⟩
    change h • (a • ι) = (h * a * k) • ι
    rw [mul_smul (h * a) k, (mem_markedFixingSubgroup_iff K L N ι k).mp hk, mul_smul h a]
  · rintro ⟨h, hPair⟩
    have ha : h • ι = ι := congrArg Prod.fst hPair
    have hb : (h * a) • ι = b • ι := (mul_smul h a ι).trans (congrArg Prod.snd hPair)
    have hk : ((h * a)⁻¹ * b) • ι = ι := by
      rw [mul_smul, ← hb, inv_smul_smul]
    exact ⟨h, (mem_markedFixingSubgroup_iff K L N ι h).mpr ha,
      (h * a)⁻¹ * b, (mem_markedFixingSubgroup_iff K L N ι _).mpr hk,
      (mul_inv_cancel_left (h * a) b).symm⟩

/-- Double cosets index simultaneous Galois orbits of pairs of sheets. -/
def galoisPairDoubleCosetEquiv :
    DoubleCoset.Quotient (H : Set G) (H : Set G) ≃ MulAction.orbitRel.Quotient G (Σ × Σ) :=
  let toOrbit : DoubleCoset.Quotient (H : Set G) (H : Set G) →
      MulAction.orbitRel.Quotient G (Σ × Σ) :=
    Quotient.lift (fun g : G => Quotient.mk'' (ι, g • ι))
      (fun a b h => Quotient.sound ((doubleCoset_rel_iff_pair_orbit K L N ι a b).mp h))
  Equiv.ofBijective toOrbit ⟨by
    intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro a b hab
    exact Quotient.sound ((doubleCoset_rel_iff_pair_orbit K L N ι a b).mpr (Quotient.exact hab)), by
    intro q
    refine Quotient.inductionOn q ?_
    rintro ⟨i, j⟩
    obtain ⟨a, rfl⟩ := galoisEmbedding_smul_surjective K L N ι i
    obtain ⟨b, rfl⟩ := galoisEmbedding_smul_surjective K L N ι j
    refine ⟨DoubleCoset.mk H H (a⁻¹ * b), ?_⟩
    change (Quotient.mk'' (ι, (a⁻¹ * b) • ι) : MulAction.orbitRel.Quotient G (Σ × Σ)) =
      Quotient.mk'' (a • ι, b • ι)
    have hPair : a • (ι, (a⁻¹ * b) • ι) = (a • ι, b • ι) := Prod.ext rfl (by
      change a • ((a⁻¹ * b) • ι) = b • ι
      rw [mul_smul, smul_inv_smul])
    rw [← hPair]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq.symm⟩

@[simp]
theorem galoisPairDoubleCosetEquiv_mk (g : G) :
    galoisPairDoubleCosetEquiv K L N ι (DoubleCoset.mk H H g) = Quotient.mk'' (ι, g • ι) := rfl

end

end CollisionIdeals
