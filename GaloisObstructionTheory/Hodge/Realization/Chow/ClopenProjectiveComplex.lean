module

public import GaloisObstructionTheory.Hodge.Collision.IdempotentModuleFibers
public import GaloisObstructionTheory.Hodge.Realization.Chow.BoundedProjectiveReassembly
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Affine clopen pull-push of a bounded projective representative

The quotient by the complement of an idempotent defines the clopen immersion.
Degreewise extension of scalars followed by restriction preserves the strict
bounds and finite projective terms. Its Euler sum retains precisely the ranks
on the chosen clopen.
-/

set_option autoImplicit false

namespace HodgeConjecture.ClopenProjectiveComplex

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

noncomputable section

universe u

variable (A : Type u) [CommRing A] (e : A)
local notation "B" => A ⧸ Ideal.span {1 - e}
local notation "φ" => Ideal.Quotient.mk (Ideal.span {1 - e})

/-- Apply extension of scalars to the quotient and restriction of scalars back to the ring. -/
def pullPush (Q : CochainComplex (ModuleCat.{u} A) ℤ) : CochainComplex (ModuleCat.{u} A) ℤ :=
  ((ModuleCat.extendScalars φ ⋙ ModuleCat.restrictScalars φ).mapHomologicalComplex (.up ℤ)).obj Q

/-- Identify the coefficient action on a restricted term with the usual tensor-product action. -/
def termEquiv (Q : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ) :
    (pullPush A e Q).X i ≃ₗ[A] (B ⊗[A] (Q.X i)) where
  toFun z := z
  invFun z := z
  map_add' _ _ := rfl
  map_smul' r z := by
    exact IsScalarTower.algebraMap_smul B r (show B ⊗[A] Q.X i from z)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A lower and upper strict bound is preserved by affine clopen pull-push. -/
theorem pullPush_bounds (Q : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ)
    (ha : Q.IsStrictlyGE a) (hb : Q.IsStrictlyLE b) :
    (pullPush A e Q).IsStrictlyGE a ∧ (pullPush A e Q).IsStrictlyLE b := by
  have hzero (i : ℤ) (h : Limits.IsZero (Q.X i)) :
      Limits.IsZero ((pullPush A e Q).X i) := by
    let : Subsingleton (Q.X i) := ModuleCat.isZero_iff_subsingleton.mp h
    exact ModuleCat.isZero_iff_subsingleton.mpr (termEquiv A e Q i).injective.subsingleton
  exact ⟨((pullPush A e Q).isStrictlyGE_iff a).mpr (fun i hi ↦ hzero i ((Q.isStrictlyGE_iff a).mp ha i hi)),
    ((pullPush A e Q).isStrictlyLE_iff b).mpr (fun i hi ↦ hzero i ((Q.isStrictlyLE_iff b).mp hb i hi))⟩

variable [IsArtinianRing A] [_root_.IsReduced A]

/-- Finite projectivity of the terms after affine clopen pull-push. -/
theorem pullPush_finite_projective (he : IsIdempotentElem e) (Q : CochainComplex (ModuleCat.{u} A) ℤ)
    (hfinite : ∀ i, Module.Finite A (Q.X i)) :
    (∀ i, Module.Finite A ((pullPush A e Q).X i)) ∧
      (∀ i, Module.Projective A ((pullPush A e Q).X i)) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · let := hfinite i
    exact Module.Finite.equiv ((termEquiv A e Q i).trans (clopenPullPushEquiv (Q.X i) e he)).symm
  · let := IsArtinianRing.isSemisimpleRing_of_isReduced A
    exact Module.projective_of_isSemisimpleRing A _

attribute [local instance] affineResidueAlgebra
local notation "Y" => Spec (CommRingCat.of A)
local notation "κ" => Scheme.residueField (Spec (CommRingCat.of A))

omit [IsArtinianRing A] [_root_.IsReduced A] in
open Classical in
/-- In the affine Euler formula the clopen pull-push retains exactly the selected coordinates. -/
theorem eulerSum_pullPush (he : IsIdempotentElem e) (Q : CochainComplex (ModuleCat.{u} A) ℤ)
    (x : Y) (a b : ℤ) :
    (∑ i ∈ Finset.Icc a b, (i.negOnePow : ℤ) •
      (Module.finrank (κ x) ((κ x) ⊗[A] ((pullPush A e Q).X i)) : ℤ)) =
      if affineResidueEvaluation A x e = 1 then
        ∑ i ∈ Finset.Icc a b, (i.negOnePow : ℤ) • (Module.finrank (κ x) ((κ x) ⊗[A] Q.X i) : ℤ)
      else 0 := by
  have hr (i : ℤ) :
      Module.finrank (κ x) ((κ x) ⊗[A] ((pullPush A e Q).X i)) =
        if affineResidueEvaluation A x e = 1 then Module.finrank (κ x) ((κ x) ⊗[A] Q.X i) else 0 := by
    let E := (termEquiv A e Q i).trans (clopenPullPushEquiv (Q.X i) e he)
    exact ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (κ x) (κ x)) E).finrank_eq).trans
      (finrank_clopenModuleSummand (Q.X i) (κ x) e he)
  by_cases hx : affineResidueEvaluation A x e = 1 <;> simp [hr, hx]

end

end HodgeConjecture.ClopenProjectiveComplex
