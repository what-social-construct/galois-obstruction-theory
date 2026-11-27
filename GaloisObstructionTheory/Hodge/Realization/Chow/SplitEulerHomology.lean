module

public import GaloisObstructionTheory.Hodge.Realization.Chow.SplitEulerRank
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Euler–Poincaré formula on a split point

For a bounded complex of finite-dimensional vector spaces, each differential
contributes its rank to two consecutive terms. These contributions cancel in
the alternating sum, giving invariance of the Euler rank under quasi-isomorphism.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitEulerRank

open CategoryTheory

noncomputable section

universe u

variable {K : Type u} [Field K]

private theorem shortComplex_rank (S : ShortComplex (ModuleCat.{u} K))
    [Module.Finite K S.X₁] [Module.Finite K S.X₂] :
    Module.finrank K S.X₂ = Module.finrank K S.homology +
      Module.finrank K S.f.hom.range + Module.finrank K S.g.hom.range := by
  have hH : Module.finrank K S.homology =
      Module.finrank K (S.g.hom.ker ⧸ S.moduleCatToCycles.range) :=
    S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  have hQ := S.moduleCatToCycles.range.finrank_quotient_add_finrank
  have hG := S.g.hom.finrank_range_add_finrank_ker
  have hF := S.f.hom.finrank_range_add_finrank_ker
  have hC := S.moduleCatToCycles.finrank_range_add_finrank_ker
  rw [show S.moduleCatToCycles.ker = S.f.hom.ker from LinearMap.ker_codRestrict ..] at hC
  omega

private def mapRank (E : BoundedComplex K) (i j : ℤ) : ℕ :=
  Module.finrank K (E.complex.d i j).hom.range

private abbrev differentialRank (E : BoundedComplex K) (i : ℤ) := mapRank E i (i + 1)

private theorem term_rank (E : BoundedComplex K) (i : ℤ) :
    Module.finrank K (E.complex.X i) = Module.finrank K (E.complex.homology i) +
      differentialRank E (i - 1) + differentialRank E i := by
  let S := E.complex.sc' (i - 1) i (i + 1)
  let : Module.Finite K S.X₁ := E.termFinite (i - 1)
  let : Module.Finite K S.X₂ := E.termFinite i
  have hH := (E.complex.homologyIsoSc' (i - 1) i (i + 1) (by simp)
    (by simp)).toLinearEquiv.finrank_eq
  rw [hH]
  simp only [differentialRank, sub_add_cancel]
  exact shortComplex_rank S

private theorem ranks_zero_outside (E : BoundedComplex K) (i : ℤ) (hi : i ∉ E.degrees) :
    Module.finrank K (E.complex.homology i) = 0 ∧ differentialRank E i = 0 := by
  let := E.zeroOutside i hi
  have h := term_rank E i
  rw [Module.finrank_zero_of_subsingleton] at h
  omega

/-- The signed sum of the term dimensions is the signed sum of the cohomology dimensions. -/
theorem eulerChar_eq_homologyEulerChar (E : BoundedComplex K) :
    E.complex.eulerChar = E.complex.homologyEulerChar := by
  let sign := fun i : ℤ ↦ ((ComplexShape.up ℤ).χ i : ℤ)
  let h := fun i : ℤ ↦ sign i * Module.finrank K (E.complex.homology i)
  let b := fun i : ℤ ↦ sign i * differentialRank E i
  have hh : Function.HasFiniteSupport h := by
    apply E.degrees.finite_toSet.subset
    apply Function.support_subset_iff'.2
    intro i hi
    simp [h, (ranks_zero_outside E i hi).1]
  have hb : Function.HasFiniteSupport b := by
    apply E.degrees.finite_toSet.subset
    apply Function.support_subset_iff'.2
    intro i hi
    simp [b, (ranks_zero_outside E i hi).2]
  have shift : (∑ᶠ i, b (i - 1)) = ∑ᶠ i, b i := finsum_comp_equiv (Equiv.subRight 1)
  have point (i : ℤ) : sign i * Module.finrank K (E.complex.X i) = h i + b i - b (i - 1) := by
    have rel : (ComplexShape.up ℤ).Rel (i - 1) i := by change i - 1 + 1 = i; omega
    have signs : sign (i - 1) = -sign i :=
      congrArg (fun x : ℤˣ ↦ (x : ℤ)) ((ComplexShape.up ℤ).χ_prev rel)
    dsimp only [h, b]
    rw [term_rank E i, signs]
    push_cast
    ring
  change (∑ᶠ i, sign i * Module.finrank K (E.complex.X i)) = ∑ᶠ i, h i
  simp_rw [point]
  have hb' : Function.HasFiniteSupport (fun i : ℤ ↦ b (i - 1)) :=
    hb.fun_comp_of_injective (Equiv.subRight 1).injective
  rw [finsum_sub_distrib (hh.fun_add hb) hb',
    finsum_add_distrib hh hb, shift]
  abel

/-- The cohomology sum may be evaluated on the chosen degree bound of the representative. -/
theorem eulerChar_eq_sum_homology (E : BoundedComplex K) :
    E.complex.eulerChar = ∑ i ∈ E.degrees,
      ((ComplexShape.up ℤ).χ i : ℤ) * Module.finrank K (E.complex.homology i) := by
  rw [eulerChar_eq_homologyEulerChar]
  apply HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset
  exact (GradedObject.finrankSupport_subset_iff _ _).2 fun i hi ↦ (ranks_zero_outside E i hi).1

/-- Degreewise isomorphic cohomology yields the same Euler rank, even for different bounds. -/
theorem eulerChar_eq_of_homologyIso {E F : BoundedComplex K}
    (h : ∀ i, E.complex.homology i ≅ F.complex.homology i) :
    E.complex.eulerChar = F.complex.eulerChar := by
  rw [eulerChar_eq_homologyEulerChar, eulerChar_eq_homologyEulerChar]
  apply finsum_congr
  intro i
  exact congrArg (fun n : ℕ ↦ ((ComplexShape.up ℤ).χ i : ℤ) * n) (h i).toLinearEquiv.finrank_eq

/-- A quasi-isomorphism of cochain representatives preserves their Euler ranks. -/
theorem eulerChar_eq_of_quasiIso {E F : BoundedComplex K} (f : E.complex ⟶ F.complex)
    [QuasiIso f] : E.complex.eulerChar = F.complex.eulerChar :=
  eulerChar_eq_of_homologyIso (fun i ↦ isoOfQuasiIsoAt f i)

end

end HodgeConjecture.SplitEulerRank
