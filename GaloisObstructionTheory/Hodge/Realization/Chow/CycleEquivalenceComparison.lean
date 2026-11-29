module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

/-!
# Comparison of homological and numerical cycle relations

Let `cl` be a rational-linear cycle class map and let `num` record the
numerical tests on the same cycle space. An inclusion of kernels induces a
surjection between the corresponding quotients. Its kernel identifies with
the numerically trivial cycles modulo the homologically trivial cycles.
The identification applies to supplied class maps and a supplied inclusion.
-/

set_option autoImplicit false

namespace HodgeConjecture.CycleEquivalenceComparison

universe u v w

variable {Z : Type u} {H : Type v} {N : Type w}
  [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
  [AddCommGroup N] [Module ℚ N]
  (cl : Z →ₗ[ℚ] H) (num : Z →ₗ[ℚ] N) (h : cl.ker ≤ num.ker)

/-- A factorization of all numerical tests through cycle classes gives the kernel inclusion. -/
theorem ker_le_of_factor (tests : H →ₗ[ℚ] N) (hnum : num = tests.comp cl) :
    cl.ker ≤ num.ker := by
  rw [hnum]
  exact cl.ker_le_ker_comp tests

/-- Send the homological class of a cycle to its numerical class. -/
abbrev quotientMap : (Z ⧸ cl.ker) →ₗ[ℚ] Z ⧸ num.ker := Submodule.factor h

@[simp] theorem quotientMap_mk (z : Z) :
    quotientMap cl num h (cl.ker.mkQ z) = num.ker.mkQ z := Submodule.factor_mk h z

theorem quotientMap_surjective : Function.Surjective (quotientMap cl num h) :=
  Submodule.factor_surjective h

/-- The kernel consists of the homological classes of numerically trivial cycles. -/
theorem ker_quotientMap : (quotientMap cl num h).ker = num.ker.map cl.ker.mkQ := by
  simp only [quotientMap, Submodule.factor, Submodule.ker_mapQ, Submodule.comap_id]

/-- The quotient of the numerical kernel by the homological kernel inside it. -/
abbrev Defect := num.ker ⧸ cl.ker.comap num.ker.subtype

/-- Restricting the homological quotient map to numerically trivial cycles identifies the
defect quotient with the kernel of the comparison. -/
noncomputable def defectEquivKernel : Defect cl num ≃ₗ[ℚ] (quotientMap cl num h).ker := by
  let f := cl.ker.mkQ.domRestrict num.ker
  have hk : f.ker = cl.ker.comap num.ker.subtype := by
    rw [LinearMap.ker_domRestrict, Submodule.ker_mkQ]
  have hr : f.range = (quotientMap cl num h).ker := by
    rw [ker_quotientMap]
    exact LinearMap.range_domRestrict _ _
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr))

@[simp] theorem defectEquivKernel_mk (z : num.ker) :
    (defectEquivKernel cl num h (Submodule.Quotient.mk z) : Z ⧸ cl.ker) =
      cl.ker.mkQ z := rfl

/-- Vanishing of the comparison kernel is equivalent to equality of the two kernels on cycles. -/
theorem ker_eq_bot_iff_ker_eq :
    (quotientMap cl num h).ker = ⊥ ↔ cl.ker = num.ker := by
  rw [ker_quotientMap, ← LinearMap.le_ker_iff_map, Submodule.ker_mkQ]
  exact ⟨le_antisymm h, Eq.ge⟩

/-- The comparison has zero kernel exactly when both class maps identify the same cycle pairs. -/
theorem ker_eq_bot_iff_collisions :
    (quotientMap cl num h).ker = ⊥ ↔ ∀ a b, cl a = cl b ↔ num a = num b := by
  rw [ker_eq_bot_iff_ker_eq]
  constructor
  · intro heq a b
    have hab : a - b ∈ cl.ker ↔ a - b ∈ num.ker := by rw [heq]
    simpa only [LinearMap.mem_ker, map_sub, sub_eq_zero] using hab
  · intro hpair
    ext z
    simpa only [LinearMap.mem_ker, map_zero] using hpair z 0

end HodgeConjecture.CycleEquivalenceComparison
