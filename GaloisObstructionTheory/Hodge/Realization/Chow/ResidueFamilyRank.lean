module

public import GaloisObstructionTheory.Hodge.Realization.Chow.ResiduePerfectK0
public import GaloisObstructionTheory.Hodge.Realization.Chow.SplitEulerHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

@[expose] public section

/-!
# Integral Euler ranks and the coordinate generators

The Euler characteristic at each point is additive on the cone presentation.
A line in degree zero supported at one point gives its integral coordinate
vector. Short exact sequences of bounded families give additive relations.
-/

set_option autoImplicit false

namespace HodgeConjecture.ResiduePerfectK0

open CategoryTheory Limits SplitEulerRank

noncomputable section

universe u w
variable {S : Type w} (k : S → Type u) [∀ s, Field (k s)]

/-- The integer-valued Euler characteristic on each point, extended to virtual families. -/
def eulerRanks : K0 k →+ (S → ℤ) :=
  lift (fun E s ↦ (E s).complex.eulerChar)
    (by
      intro E F h
      funext s
      obtain ⟨f, hf⟩ := h s
      exact eulerChar_eq_of_quasiIso (E := E s) (F := F s) f)
    (by
      intro E F G h
      funext s
      obtain ⟨f, ⟨i⟩⟩ := h s
      let hIso : IsIso (show (G s).complex ⟶ (boundedCone (E := E s) (F := F s) f).complex from i.hom) := i.isIso_hom
      exact (eulerChar_eq_of_quasiIso (E := G s) (F := boundedCone (E := E s) (F := F s) f)
        i.hom).trans (eulerChar_boundedCone (E := E s) (F := F s) f))

@[simp] theorem eulerRanks_ofFamily (E : Family k) (s : S) :
    eulerRanks k (ofFamily E) s = (E s).complex.eulerChar :=
  congrFun (lift_ofFamily ..) s

variable {k}

theorem ofFamily_iso {E F : Family k} (h : ∀ s, Nonempty ((E s).complex ≅ (F s).complex)) :
    ofFamily E = ofFamily F :=
  ofFamily_quasi fun s ↦ ⟨(h s).some.hom, inferInstance⟩

@[simp] theorem ofFamily_zero : ofFamily (fun s ↦ zeroComplex (k s)) = 0 := by
  have h := ofFamily_cone (k := k) (E := fun s ↦ zeroComplex (k s))
    (F := fun s ↦ zeroComplex (k s)) (G := fun s ↦ zeroComplex (k s))
    fun s ↦ ⟨0, nonempty_zeroComplex_iso_mappingCone (k s)⟩
  simpa only [sub_self] using h

/-- Short exact sequences of complexes give the additive relation in the family quotient. -/
theorem ofFamily_shortExact {E F G : Family k} (f : ∀ s, (E s).complex ⟶ (F s).complex)
    (g : ∀ s, (F s).complex ⟶ (G s).complex) (hfg : ∀ s, f s ≫ g s = 0)
    (hex : ∀ s, (ShortComplex.mk (f s) (g s) (hfg s)).ShortExact) :
    ofFamily F = ofFamily E + ofFamily G := by
  let C : Family k := fun s ↦ boundedCone (E := E s) (F := F s) (f s)
  have hC : ofFamily C = ofFamily F - ofFamily E :=
    ofFamily_cone (fun s ↦ ⟨f s, ⟨Iso.refl _⟩⟩)
  have hG : ofFamily C = ofFamily G := ofFamily_quasi fun s ↦
    ⟨CochainComplex.mappingCone.descShortComplex (ShortComplex.mk (f s) (g s) (hfg s)),
     CochainComplex.mappingCone.quasiIso_descShortComplex (hex s)⟩
  rw [← hG, hC]
  abel

/-- One copy of a coefficient field in the given cochain degree. -/
def fieldLine (K : Type u) [Field K] (j : ℤ) : BoundedComplex K where
  complex := (CochainComplex.singleFunctor (ModuleCat.{u} K) j).obj (ModuleCat.of K K)
  degrees := {j}
  zeroOutside i hi := ModuleCat.isZero_iff_subsingleton.mp
    (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simpa using hi))
  termFinite i := by
    by_cases hi : i = j
    · subst i
      exact Module.Finite.equiv (HomologicalComplex.singleObjXSelf
        (ComplexShape.up ℤ) j (ModuleCat.of K K)).symm.toLinearEquiv
    · let := ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) j (ModuleCat.of K K) i hi)
      exact Module.Finite.of_surjective (0 : K →ₗ[K] _) (fun v ↦ ⟨0, Subsingleton.elim _ _⟩)

/-- The one-dimensional complex in degree `j` supported at `s`. -/
def coordinateLine (k : S → Type u) [∀ s, Field (k s)] (s : S) (j : ℤ) : Family k :=
  restrictExtend {s} (fun x ↦ fieldLine (k x) j)

@[simp] theorem eulerChar_fieldLine (K : Type u) [Field K] (j : ℤ) :
    (fieldLine K j).complex.eulerChar = ((ComplexShape.up ℤ).χ j : ℤ) := by
  rw [eulerChar_eq_sum _ _ (fieldLine K j).zeroOutside]
  have hdim := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j
    (ModuleCat.of K K)).toLinearEquiv.finrank_eq
  change Module.finrank K ((fieldLine K j).complex.X j) = Module.finrank K K at hdim
  change _ = _ at hdim
  change (∑ i ∈ ({j} : Finset ℤ), ((ComplexShape.up ℤ).χ i : ℤ) *
    Module.finrank K ((fieldLine K j).complex.X i)) = _
  simp [hdim]

open Classical in
@[simp] theorem eulerRanks_coordinateLine (s x : S) (j : ℤ) :
    eulerRanks k (ofFamily (coordinateLine k s j)) x =
      if x = s then ((ComplexShape.up ℤ).χ j : ℤ) else 0 := by
  classical
  by_cases hx : x = s <;> simp [coordinateLine, ResiduePerfectK0.restrictExtend, hx]

open Classical in
/-- Clopen restriction and extension by zero retains precisely the indicated Euler ranks. -/
theorem eulerRanks_clopenProjector (D : Set S) (z : K0 k) :
    eulerRanks k (clopenProjector k D z) = D.indicator (eulerRanks k z) := by
  let ind : (S → ℤ) →+ (S → ℤ) :=
    { toFun := D.indicator
      map_zero' := by ext s; by_cases hs : s ∈ D <;> simp [hs]
      map_add' := fun f g ↦ by ext s; by_cases hs : s ∈ D <;> simp [hs] }
  have h : (eulerRanks k).comp (clopenProjector k D) = ind.comp (eulerRanks k) := by
    apply hom_ext
    intro E
    funext s
    by_cases hs : s ∈ D <;> simp [ind, restrictExtend, hs]
  exact DFunLike.congr_fun h z

end

end HodgeConjecture.ResiduePerfectK0
