module

public import GaloisObstructionTheory.Hodge.Collision.ArtinianModuleFibers
public import GaloisObstructionTheory.Hodge.Collision.ResidueFiberReassembly
public import StacksFrontier.KTheory.Grothendieck.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

@[expose] public section

/-! # Residue-field ranks of the projective Grothendieck group

Over a reduced Artinian ring, two finite projective modules with the same
fiber dimensions are isomorphic. Reassembling free spaces of prescribed
dimensions at the points realizes every vector of nonnegative ranks.
-/

namespace HodgeConjecture.AffineK0

open AlgebraicGeometry
open scoped TensorProduct

noncomputable section

universe u
variable (A : Type u) [CommRing A]

local notation "X" => Spec (CommRingCat.of A)
local notation "κ" => Scheme.residueField (Spec (CommRingCat.of A))

attribute [local instance] affineResidueAlgebra

/-- The integer rank of a finite projective module at each point of the affine scheme. -/
def fiberRanks (M : FGProj A) : X → ℤ := fun x ↦
  Module.finrank (κ x) ((κ x) ⊗[A] M.carrier)

private theorem fiberRanks_prod (M N : FGProj A) :
    fiberRanks A (M.directSum N) = fiberRanks A M + fiberRanks A N := by
  funext x
  change (Module.finrank (κ x) ((κ x) ⊗[A] (M.carrier × N.carrier)) : ℤ) = _
  rw [(TensorProduct.prodRight A (κ x) (κ x) M.carrier N.carrier).finrank_eq]
  simp [fiberRanks, Module.finrank_prod]

private theorem fiberRanks_iso (M N : FGProj A) (e : M.carrier ≃ₗ[A] N.carrier) :
    fiberRanks A M = fiberRanks A N := by
  funext x
  unfold fiberRanks
  exact_mod_cast (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (κ x) (κ x)) e).finrank_eq

/-- The fiber-rank vector descends along the sum and isomorphism relations. -/
def ringRankHom : K0 A →+ (X → ℤ) :=
  QuotientAddGroup.lift (K0.rels A) (FreeAbelianGroup.lift (fiberRanks A)) <| by
    rw [K0.rels, AddSubgroup.closure_le]
    rintro _ (⟨M, N, rfl⟩ | ⟨M, N, ⟨e⟩, rfl⟩)
    · simp [fiberRanks_prod]
    · simp [fiberRanks_iso A M N e]

@[simp] theorem ringRankHom_mk (M : FGProj A) :
    ringRankHom A (K0.mk M) = fiberRanks A M :=
  FreeAbelianGroup.lift_apply_of _ _

private theorem exists_sub_classes (z : K0 A) :
    ∃ M N : FGProj A, z = K0.mk M - K0.mk N := by
  let O := FGProj.free A 0
  have hO : K0.mk O = 0 := by rw [K0.mk_free]; simp
  obtain ⟨v, rfl⟩ := (QuotientAddGroup.mk'_surjective (K0.rels A)) z
  induction v using FreeAbelianGroup.induction_on with
  | zero => exact ⟨O, O, by simp⟩
  | of M => exact ⟨M, O, by simp [hO]⟩
  | neg M _ => exact ⟨O, M, by simp [hO]⟩
  | add a b ha hb =>
    obtain ⟨M, N, h₁⟩ := ha
    obtain ⟨P, Q, h₂⟩ := hb
    exact ⟨M.directSum P, N.directSum Q, by
      rw [map_add, h₁, h₂, K0.mk_directSum_eq, K0.mk_directSum_eq]; abel⟩

variable [IsArtinianRing A] [_root_.IsReduced A]

theorem ringRankHom_injective : Function.Injective (ringRankHom A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨M, N, rfl⟩ := exists_sub_classes A z
  rw [map_sub, sub_eq_zero, ringRankHom_mk, ringRankHom_mk] at hz
  apply sub_eq_zero.mpr (K0.mk_eq_of_iso _ _ _)
  let e (x : X) : ((κ x) ⊗[A] M.carrier) ≃ₗ[κ x] ((κ x) ⊗[A] N.carrier) :=
    LinearEquiv.ofFinrankEq _ _ (by
      have h := congrFun hz x
      unfold fiberRanks at h
      exact_mod_cast h)
  exact (artinianModuleFiberEquiv A M.carrier) ≪≫ₗ
    LinearEquiv.piCongrRight (fun x ↦ (e x).restrictScalars A) ≪≫ₗ
    (artinianModuleFiberEquiv A N.carrier).symm

/-- The product of free spaces of dimensions n(x) over the residue fields. -/
private def coordinateFree (n : X → ℕ) : FGProj A := by
  let : Finite X := inferInstanceAs (Finite (PrimeSpectrum A))
  let : Module.Finite A ((x : X) → κ x) :=
    Module.Finite.equiv (artinianResidueProductAlgEquiv A A).toLinearEquiv
  let : ∀ x : X, Module.Finite A (κ x) := fun x ↦
    Module.Finite.of_pi (fun y : X ↦ ↥(κ y)) x
  let := IsArtinianRing.isSemisimpleRing_of_isReduced A
  exact { carrier := (x : X) → (Fin (n x) → κ x), projective := Module.projective_of_isSemisimpleRing A _ }

private theorem fiberRanks_coordinateFree (n : X → ℕ) (x : X) :
    fiberRanks A (coordinateFree A n) x = n x := by
  let V (y : X) : ModuleCat.{u} (κ y) := ModuleCat.of (κ y) (Fin (n y) → κ y)
  have h := (ResidueFiberReassembly.equiv A V x).finrank_eq
  change (Module.finrank (κ x) ((κ x) ⊗[A] ((y : X) → Fin (n y) → κ y)) : ℤ) = _
  exact_mod_cast h.trans (finrank_fin_fun _)

theorem ringRankHom_surjective : Function.Surjective (ringRankHom A) := by
  intro r
  let n (x : X) := (r x).toNat
  let m (x : X) := (-r x).toNat
  refine ⟨K0.mk (coordinateFree A n) - K0.mk (coordinateFree A m), ?_⟩
  funext x
  simp only [map_sub, ringRankHom_mk, Pi.sub_apply, fiberRanks_coordinateFree, n, m]
  omega

/-- The projective Grothendieck group of a reduced Artinian ring, in fiber-rank coordinates. -/
def ringRankEquiv : K0 A ≃+ (X → ℤ) :=
  AddEquiv.ofBijective (ringRankHom A) ⟨ringRankHom_injective A, ringRankHom_surjective A⟩

@[simp] theorem ringRankEquiv_mk (M : FGProj A) (x : X) :
    ringRankEquiv A (K0.mk M) x = (Module.finrank (κ x) ((κ x) ⊗[A] M.carrier) : ℤ) :=
  congrFun (ringRankHom_mk A M) x

end

end HodgeConjecture.AffineK0
