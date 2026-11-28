module

public import GaloisObstructionTheory.Hodge.Realization.Chow.ResidueFamilyClass
public import GaloisObstructionTheory.Hodge.Realization.Chow.ResidueLineShift

@[expose] public section

/-!
# The integral rank classification of the residue-family quotient

For finitely many points the inverse to the Euler-rank map sends an integral
function to the corresponding combination of degree-zero coordinate lines.
Generation by shifted lines proves that the two maps are inverse on every class.
-/

set_option autoImplicit false

namespace HodgeConjecture.ResiduePerfectK0

noncomputable section

universe u w
variable {S : Type w} (k : S → Type u) [∀ s, Field (k s)] [Finite S]

/-- Give the degree-zero line at each point its specified integer multiplicity. -/
def ofEulerRanks : (S → ℤ) →+ K0 k := by
  let := Fintype.ofFinite S
  exact
    { toFun := fun r ↦ ∑ s, r s • ofFamily (coordinateLine k s 0)
      map_zero' := by simp
      map_add' := fun f g ↦ by simp [add_smul, Finset.sum_add_distrib] }

omit [Finite S] in
open Classical in
private theorem eulerChar_line_zero (s x : S) :
    (coordinateLine k s 0 x).complex.eulerChar = if x = s then 1 else 0 := by
  by_cases h : x = s <;> simp [coordinateLine, ResiduePerfectK0.restrictExtend, h, ComplexShape.χ]

@[simp] theorem eulerRanks_ofEulerRanks (r : S → ℤ) :
    eulerRanks k (ofEulerRanks k r) = r := by
  classical
  let := Fintype.ofFinite S
  funext s
  simp [ofEulerRanks, Finset.sum_apply, eulerChar_line_zero, mul_ite]

private theorem ofEulerRanks_coordinateLine (s : S) :
    ofEulerRanks k (eulerRanks k (ofFamily (coordinateLine k s 0))) =
      ofFamily (coordinateLine k s 0) := by
  classical
  let := Fintype.ofFinite S
  simp [ofEulerRanks, eulerChar_line_zero, ite_smul]

@[simp] theorem ofEulerRanks_eulerRanks (z : K0 k) : ofEulerRanks k (eulerRanks k z) = z := by
  let f := (ofEulerRanks k).comp (eulerRanks k)
  let g := AddMonoidHom.id (K0 k)
  have h : f = g := by
    apply hom_ext
    intro E
    apply ofFamily_mem_of_coordinateLines (f.eqLocus g) _ E
    intro s j
    rw [coordinateLine_class_shift]
    apply AddSubgroup.zsmul_mem
    exact ofEulerRanks_coordinateLine k s
  exact DFunLike.congr_fun h z

/-- The virtual residue-family class is completely determined by its integral Euler ranks. -/
def eulerRanksEquiv : K0 k ≃+ (S → ℤ) where
  toFun := eulerRanks k
  invFun := ofEulerRanks k
  left_inv := ofEulerRanks_eulerRanks k
  right_inv := eulerRanks_ofEulerRanks k
  map_add' := map_add _

@[simp] theorem eulerRanksEquiv_ofFamily (E : Family k) (s : S) :
    eulerRanksEquiv k (ofFamily E) s = (E s).complex.eulerChar :=
  eulerRanks_ofFamily k E s

theorem eulerRanksEquiv_clopen (D : Set S) (z : K0 k) :
    eulerRanksEquiv k (clopenProjector k D z) = D.indicator (eulerRanksEquiv k z) :=
  eulerRanks_clopenProjector D z

/-- The two complementary clopens recover an integral virtual class. -/
theorem clopenProjector_add_compl (D : Set S) (z : K0 k) :
    clopenProjector k D z + clopenProjector k Dᶜ z = z := by
  classical
  apply (eulerRanksEquiv k).injective
  rw [map_add, eulerRanksEquiv_clopen, eulerRanksEquiv_clopen]
  funext s
  by_cases hs : s ∈ D <;> simp [hs]

end

end HodgeConjecture.ResiduePerfectK0
