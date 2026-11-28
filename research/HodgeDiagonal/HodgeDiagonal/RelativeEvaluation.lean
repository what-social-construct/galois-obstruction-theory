import HodgeDiagonal.AffineEvaluation
import Lib.Cohomology.Etale.RelativeChains

/-!
# Degree-zero classes with supports

For any omitted subfunctor, forgetting support identifies degree-zero Hodge
classes with the kernel of restriction. For a represented affine complement
in a formally unramified affine scheme, that kernel is the kernel of the
coordinate algebra map.
-/

noncomputable section

open CategoryTheory New.Variety Function

namespace HodgeConjecture.HodgeDiagonal

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : CommAlg k ⥤ Type 1}

private theorem relativeHodgeZero_exact (U : Subfunctor X) :
    Injective (HodgeH.map (q := 0) (relFreeAb.π U)) ∧
      Exact (HodgeH.map (q := 0) (relFreeAb.π U)) (HodgeH.map (freeAb.map U.ι)) := by
  obtain ⟨_, h⟩ := relFreeAb.shortExact U
  let seq := LongExactSeq.contravariant
    (h.map_of_exact (restrictAlong (HodgeTest.sqZeroExt (k := k)))) hodgeCoeff
  exact ⟨seq.injective_f, seq.exact_f_g 0⟩

/-- Forgetting support is a linear isomorphism onto the kernel of restriction
to the omitted subfunctor. -/
def relativeHodgeZeroEquivKer (U : Subfunctor X) :
    HodgeH (relFreeAb U) 0 ≃ₗ[k] LinearMap.ker (HodgeH.map (q := 0) (freeAb.map U.ι)) :=
  let f := HodgeH.map (q := 0) (relFreeAb.π U)
  let g := HodgeH.map (q := 0) (freeAb.map U.ι)
  let h := relativeHodgeZero_exact U
  LinearEquiv.ofBijective (f.codRestrict (LinearMap.ker g) h.2.apply_apply_eq_zero)
    ⟨fun _ _ e ↦ h.1 (congrArg Subtype.val e), fun y ↦ by
      obtain ⟨x, hx⟩ := (h.2 y.val).mp y.property
      exact ⟨x, Subtype.ext hx⟩⟩

/-- The underlying absolute class of the kernel-valued isomorphism is precisely
the pullback along the quotient of the free abelian functor. -/
@[simp] theorem relativeHodgeZeroEquivKer_val (U : Subfunctor X) (δ : HodgeH (relFreeAb U) 0) :
    (relativeHodgeZeroEquivKer U δ).val = HodgeH.map (relFreeAb.π U) δ := rfl

/-- For a represented affine complement the forgetful map is the inclusion of
the kernel of the coordinate restriction `j`. The compatibility hypothesis
says that the chosen representation induces the given inclusion of points. -/
def representedRelativeHodgeZeroEquivKer (C D : CommAlg k) [Algebra.FormallyUnramified k C]
    [Algebra.FormallyUnramified k D] (U : Subfunctor X) (j : C ⟶ D)
    (eX : reprBy C ≅ X) (eU : reprBy D ≅ U.toFunctor)
    (hj : eU.hom ≫ U.ι = reprMap j ≫ eX.hom) :
    HodgeH (relFreeAb U) 0 ≃+ j.hom.toAddMonoidHom.ker := by
  let a := representedHodgeZeroEquiv C eX
  let b := representedHodgeZeroEquiv D eU
  let f := HodgeH.map (q := 0) (relFreeAb.π U)
  let g := HodgeH.map (q := 0) (freeAb.map U.ι)
  have hr (ξ : HodgeH (freeAb.obj X) 0) : g ξ = 0 ↔ j (a ξ) = 0 := by
    have hcomp : b (g ξ) = j (a ξ) := by
      change affineHodgeZeroEquiv D (HodgeH.map (freeAb.map eU.hom)
        (HodgeH.map (freeAb.map U.ι) ξ)) = _
      rw [hodgeZero_pullback_comp, hj, ← hodgeZero_pullback_comp]
      exact affineHodgeZeroEquiv_natural C D j (HodgeH.map (freeAb.map eX.hom) ξ)
    rw [← hcomp, map_eq_zero_iff b b.injective]
  obtain ⟨hf, hfg⟩ := relativeHodgeZero_exact U
  let F := a.toAddMonoidHom.comp f.toAddMonoidHom
  refine AddEquiv.ofBijective (F.codRestrict j.hom.toAddMonoidHom.ker fun x ↦
    (hr (f x)).mp (hfg.apply_apply_eq_zero x)) ?_
  refine ⟨fun _ _ h ↦ hf (a.injective (congrArg Subtype.val h)), fun y ↦ ?_⟩
  obtain ⟨ξ, hξ⟩ := a.surjective y.val
  have hy : j (a ξ) = 0 := by
    rw [hξ]
    exact y.property
  obtain ⟨x, hx⟩ := (hfg ξ).mp ((hr ξ).mpr hy)
  exact ⟨x, Subtype.ext ((congrArg a hx).trans hξ)⟩

/-- Forgetting support followed by ordinary evaluation gives the underlying
coordinate of the relative equivalence. -/
@[simp] theorem representedRelativeHodgeZeroEquivKer_val (C D : CommAlg k)
    [Algebra.FormallyUnramified k C] [Algebra.FormallyUnramified k D]
    (U : Subfunctor X) (j : C ⟶ D) (eX : reprBy C ≅ X) (eU : reprBy D ≅ U.toFunctor)
    (hj : eU.hom ≫ U.ι = reprMap j ≫ eX.hom) (δ : HodgeH (relFreeAb U) 0) :
    (representedRelativeHodgeZeroEquivKer C D U j eX eU hj δ).val =
      representedHodgeZeroEquiv C eX (HodgeH.map (relFreeAb.π U) δ) := rfl

end HodgeConjecture.HodgeDiagonal
