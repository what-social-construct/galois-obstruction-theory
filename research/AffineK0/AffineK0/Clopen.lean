module

public import AffineK0.RingRank
public import GaloisObstructionTheory.Hodge.Collision.IdempotentModuleFibers
public import GaloisObstructionTheory.Hodge.Realization.Chow.ResidueFamilyRankEquiv

@[expose] public section

/-!
# Restriction and extension by zero on affine Grothendieck groups

For the clopen defined by an idempotent `e`, pullback tensors with the
quotient by `1-e`. Pushforward regards the result as a module over the
original ring. We descend this operation on finite projective generators
and compute its fiber ranks.
-/

namespace HodgeConjecture.AffineK0

open AlgebraicGeometry
open scoped TensorProduct

noncomputable section

universe u
variable (A : Type u) [CommRing A] [IsArtinianRing A] [_root_.IsReduced A]

local notation "X" => Spec (CommRingCat.of A)
local notation "κ" => Scheme.residueField (Spec (CommRingCat.of A))
attribute [local instance] affineResidueAlgebra

/-- The finite projective module obtained by affine pullback to the clopen
and pushforward along the same inclusion. -/
def clopenPullPushModule (e : A) (he : IsIdempotentElem e) (M : FGProj A) : FGProj A where
  carrier := (A ⧸ Ideal.span {1 - e}) ⊗[A] M.carrier
  finite := Module.Finite.equiv (clopenPullPushEquiv M.carrier e he).symm
  projective := by
    let := IsArtinianRing.isSemisimpleRing_of_isReduced A
    exact Module.projective_of_isSemisimpleRing A _

/-- The affine clopen action on virtual classes, by descent from the pull-push
on modules along the ring quotient. -/
def ringClopenAction (e : A) (he : IsIdempotentElem e) : K0 A →+ K0 A :=
  QuotientAddGroup.lift (K0.rels A)
    (FreeAbelianGroup.lift fun M ↦ K0.mk (clopenPullPushModule A e he M)) <| by
    let B := A ⧸ Ideal.span {1 - e}
    apply (AddSubgroup.closure_le _).mpr
    rintro _ (⟨M, N, rfl⟩ | ⟨M, N, ⟨i⟩, rfl⟩)
    · have h := K0.mk_eq_of_iso (clopenPullPushModule A e he (M.directSum N))
          ((clopenPullPushModule A e he M).directSum (clopenPullPushModule A e he N))
          (TensorProduct.prodRight A A B M.carrier N.carrier)
      rw [K0.mk_directSum_eq] at h
      simp [h]
    · have h := K0.mk_eq_of_iso (clopenPullPushModule A e he M) (clopenPullPushModule A e he N)
          (TensorProduct.congr (LinearEquiv.refl A B) i)
      simp [h]

@[simp] theorem ringClopenAction_mk (e : A) (he : IsIdempotentElem e) (M : FGProj A) :
    ringClopenAction A e he (K0.mk M) = K0.mk (clopenPullPushModule A e he M) :=
  FreeAbelianGroup.lift_apply_of _ _

/-- The locus cut out by the clopen quotient is where the idempotent has residue one. -/
def clopenSupport (e : A) : Set X := {x | affineResidueEvaluation A x e = 1}

open Classical in
theorem ringRankEquiv_clopen (e : A) (he : IsIdempotentElem e) (z : K0 A) (x : X) :
    ringRankEquiv A (ringClopenAction A e he z) x =
      (clopenSupport A e).indicator (ringRankEquiv A z) x := by
  classical
  let ev : (X → ℤ) →+ ℤ := Pi.evalAddMonoidHom _ x
  let select : (X → ℤ) →+ ℤ := if x ∈ clopenSupport A e then ev else 0
  have h : (ev.comp (ringRankEquiv A).toAddMonoidHom).comp (ringClopenAction A e he) =
      select.comp (ringRankEquiv A).toAddMonoidHom := by
    apply QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ ?_)
    intro M
    change ringRankEquiv A (ringClopenAction A e he (K0.mk M)) x = select (ringRankEquiv A (K0.mk M))
    rw [ringClopenAction_mk, ringRankEquiv_mk]
    change (Module.finrank (κ x) ((κ x) ⊗[A] ((A ⧸ Ideal.span {1 - e}) ⊗[A] M.carrier)) : ℤ) = _
    rw [(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (κ x) (κ x))
      (clopenPullPushEquiv M.carrier e he)).finrank_eq, finrank_clopenModuleSummand M.carrier (κ x) e he]
    by_cases hx : x ∈ clopenSupport A e
    · simp [select, ev, hx, show algebraMap A (κ x) e = 1 from hx, ringRankEquiv_mk]
    · simp [select, hx, show algebraMap A (κ x) e ≠ 1 from hx]
  have hz := DFunLike.congr_fun h z
  by_cases hx : x ∈ clopenSupport A e <;> simpa [select, ev, hx] using hz

local instance : Finite X := inferInstanceAs (Finite (PrimeSpectrum A))

/-- Send a residue-family class to the finite-projective class with the same fiber ranks. -/
def familyRingEquiv : ResiduePerfectK0.K0 (fun x : X ↦ ↥(κ x)) ≃+ K0 A :=
  (ResiduePerfectK0.eulerRanksEquiv _).trans (ringRankEquiv A).symm

@[simp] theorem ringRankEquiv_familyRingEquiv (z : ResiduePerfectK0.K0 (fun x : X ↦ ↥(κ x))) :
    ringRankEquiv A (familyRingEquiv A z) = ResiduePerfectK0.eulerRanks _ z :=
  (ringRankEquiv A).apply_symm_apply _

/-- Under the family comparison the operation on modules induced by the
geometric quotient retains exactly the family over the clopen. -/
theorem familyRingEquiv_clopen (e : A) (he : IsIdempotentElem e)
    (z : ResiduePerfectK0.K0 (fun x : X ↦ ↥(κ x))) :
    familyRingEquiv A (ResiduePerfectK0.clopenProjector _ (clopenSupport A e) z) =
      ringClopenAction A e he (familyRingEquiv A z) := by
  apply (ringRankEquiv A).injective
  funext x
  rw [ringRankEquiv_clopen, ringRankEquiv_familyRingEquiv, ringRankEquiv_familyRingEquiv,
    ResiduePerfectK0.eulerRanks_clopenProjector]

section Collision

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L]

local notation "C" => CollisionAlgebra K L
local notation "eΔ" => finiteSeparableDiagonalIdempotent K L

@[simp] theorem clopenSupport_diagonal : clopenSupport C eΔ =
    Set.range (affineCollisionSpecDiagonalInclusion K L) := by
  classical
  ext x
  simp only [clopenSupport, Set.mem_ofPred_eq, affineResidueEvaluation_diagonalIdempotent]
  split_ifs <;> simp_all

@[simp] theorem clopenSupport_residual : clopenSupport C (1 - eΔ) =
    Set.range (affineCollisionSpecResidualInclusion K L) := by
  classical
  ext x
  simp only [clopenSupport, Set.mem_ofPred_eq, affineResidueEvaluation_residualIdempotent]
  split_ifs <;> simp_all

end Collision

end
end HodgeConjecture.AffineK0
