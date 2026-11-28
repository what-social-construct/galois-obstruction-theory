module

public import GaloisObstructionTheory.Hodge.Realization.Chow.ResidueFamilyRank

@[expose] public section

/-!
# Generation by coordinate lines

At a point where a bounded family is nonzero, take a line in its highest
nonzero term. This gives a subcomplex. Its quotient has smaller total
dimension, and the associated short exact sequence gives induction in
the Grothendieck group.
-/

set_option autoImplicit false

namespace HodgeConjecture.ResiduePerfectK0

open CategoryTheory Limits SplitEulerRank

noncomputable section

universe u w
variable {K : Type u} [Field K]

private def boundedCokernel {E F : BoundedComplex K} (f : E.complex ⟶ F.complex) :
    BoundedComplex K where
  complex := cokernel f
  degrees := F.degrees
  termFinite i := by
    let := F.termFinite i
    exact Module.Finite.of_surjective ((cokernel.π f).f i).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  zeroOutside i hi := by
    let := F.zeroOutside i hi
    have hs := (ModuleCat.epi_iff_surjective ((cokernel.π f).f i)).mp inferInstance
    constructor
    intro a b
    obtain ⟨x, rfl⟩ := hs a
    obtain ⟨y, rfl⟩ := hs b
    exact congrArg _ (Subsingleton.elim x y)

private theorem highestTerm (E : BoundedComplex K) (h : ∃ i, Nontrivial (E.complex.X i)) :
    ∃ j ∈ E.degrees, Nontrivial (E.complex.X j) ∧ ∀ i, j < i → Subsingleton (E.complex.X i) := by
  classical
  let I := E.degrees.filter fun i ↦ Nontrivial (E.complex.X i)
  have hin (i : ℤ) (hi : Nontrivial (E.complex.X i)) : i ∈ I := by
    refine Finset.mem_filter.mpr ⟨?_, hi⟩
    by_contra h
    exact not_nontrivial_iff_subsingleton.mpr (E.zeroOutside i h) hi
  obtain ⟨i, hi⟩ := h
  have hI : I.Nonempty := ⟨i, hin i hi⟩
  obtain ⟨hmem, hnon⟩ := Finset.mem_filter.mp (I.max'_mem hI)
  refine ⟨_, hmem, hnon, fun j hj ↦ ?_⟩
  apply not_nontrivial_iff_subsingleton.mp
  exact fun hn ↦ hj.not_ge (Finset.le_max' I j (hin j hn))

private theorem lineInHighestTerm (E : BoundedComplex K) (j : ℤ)
    (hn : Nontrivial (E.complex.X j)) (hb : ∀ i, j < i → Subsingleton (E.complex.X i)) :
    ∃ f : (fieldLine K j).complex ⟶ E.complex, Mono f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E.complex.X j)
  let l : ModuleCat.of K K ⟶ E.complex.X j := ModuleCat.ofHom
    (LinearMap.toSpanSingleton K (E.complex.X j) v)
  let : Mono l := (ModuleCat.mono_iff_injective _).mpr (smul_left_injective K hv)
  let f : (fieldLine K j).complex ⟶ E.complex := HomologicalComplex.mkHomFromSingle l
    (fun i hi ↦ (ModuleCat.isZero_iff_subsingleton.mpr (hb i (by
      change j + 1 = i at hi
      omega))).eq_of_tgt _ _)
  refine ⟨f, HomologicalComplex.mono_of_mono_f _ (fun i ↦ ?_)⟩
  by_cases hi : i = j
  · subst i
    dsimp [f]
    rw [HomologicalComplex.mkHomFromSingle_f]
    exact mono_comp (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j (ModuleCat.of K K)).hom l
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) j (ModuleCat.of K K) i hi).mono _

private lemma finrank_cokernel_le {E F : BoundedComplex K} (f : E.complex ⟶ F.complex) (i : ℤ) :
    Module.finrank K ((cokernel f).X i) ≤ Module.finrank K (F.complex.X i) := by
  let := F.termFinite i
  exact LinearMap.finrank_le_finrank_of_surjective
    ((ModuleCat.epi_iff_surjective ((cokernel.π f).f i)).mp inferInstance)

private lemma finrank_cokernel_lt {E F : BoundedComplex K} (f : E.complex ⟶ F.complex)
    [Mono f] (i : ℤ) (h : Nontrivial (E.complex.X i)) :
    Module.finrank K ((cokernel f).X i) < Module.finrank K (F.complex.X i) := by
  let p := (cokernel.π f).f i
  have hp := (ModuleCat.epi_iff_surjective p).mp inferInstance
  let := F.termFinite i
  let : Module.Finite K ((cokernel f).X i) := Module.Finite.of_surjective p.hom hp
  apply lt_of_le_of_ne (finrank_cokernel_le f i)
  intro heq
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq.symm
    (f := p.hom)).mpr hp
  have : Mono p := (ModuleCat.mono_iff_injective _).mpr hinj
  have hf : f.f i = 0 := by
    rw [← cancel_mono p, zero_comp]
    exact congrArg (fun t ↦ HomologicalComplex.Hom.f t i) (cokernel.condition f)
  have hzero : IsZero (E.complex.X i) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← cancel_mono (f.f i), hf]
    simp
  exact not_nontrivial_iff_subsingleton.mpr (ModuleCat.isZero_iff_subsingleton.mp hzero) h

variable {S : Type w} {k : S → Type u} [∀ s, Field (k s)]

private theorem class_zero_of_terms {E : Family k}
    (h : ∀ s i, Subsingleton ((E s).complex.X i)) : ofFamily E = 0 := by
  rw [← ofFamily_zero (k := k)]
  apply ofFamily_iso
  intro s
  refine ⟨IsZero.iso ?_ HomologicalComplex.isZero_zero⟩
  apply (IsZero.iff_id_eq_zero _).mpr
  apply HomologicalComplex.hom_ext
  intro i
  exact (ModuleCat.isZero_iff_subsingleton.mpr (h s i)).eq_of_src _ _

private theorem exists_coordinateLine_mono (E : Family k) (s : S) (j : ℤ)
    (hn : Nontrivial ((E s).complex.X j)) (hb : ∀ i, j < i → Subsingleton ((E s).complex.X i)) :
    ∃ f : ∀ x, ((coordinateLine k s j) x).complex ⟶ (E x).complex, ∀ x, Mono (f x) := by
  classical
  apply Classical.skolem.mp
  intro x
  by_cases hx : x = s
  · subst x
    have he : coordinateLine k s j s = fieldLine (k s) j := by
      simp [coordinateLine, ResiduePerfectK0.restrictExtend]
    rw [he]
    exact lineInHighestTerm (E s) j hn hb
  · have he : coordinateLine k s j x = zeroComplex (k x) := by
      simp [coordinateLine, ResiduePerfectK0.restrictExtend, hx]
    rw [he]
    exact ⟨0, (show IsZero (zeroComplex (k x)).complex from HomologicalComplex.isZero_zero).mono _⟩

private theorem coordinateLine_nontrivial (s : S) (j : ℤ) :
    Nontrivial (((coordinateLine k s j) s).complex.X j) := by
  classical
  rw [coordinateLine, restrictExtend, ite_eq_left (Set.mem_singleton s)]
  exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j
    (ModuleCat.of (k s) (k s))).toLinearEquiv.toEquiv.nontrivial

private def totalDimension [Fintype S] (E : Family k) : ℕ :=
  ∑ s, ∑ i ∈ (E s).degrees, Module.finrank (k s) ((E s).complex.X i)

/-- A subgroup containing the classes of all shifted coordinate lines contains all families. -/
theorem ofFamily_mem_of_coordinateLines [Finite S] (T : AddSubgroup (K0 k))
    (hT : ∀ s j, ofFamily (coordinateLine k s j) ∈ T) (E : Family k) : ofFamily E ∈ T := by
  classical
  let := Fintype.ofFinite S
  induction hn : totalDimension E using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases h : ∀ s i, Subsingleton ((E s).complex.X i)
    · rw [class_zero_of_terms h]
      exact T.zero_mem
    push Not at h
    obtain ⟨s, i, hi⟩ := h
    obtain ⟨j, hj, hnon, hb⟩ := highestTerm (E s) ⟨i, hi⟩
    obtain ⟨f, hf⟩ := exists_coordinateLine_mono E s j hnon hb
    let L := coordinateLine k s j
    let G : Family k := fun x ↦ boundedCokernel (E := L x) (F := E x) (f x)
    have hE : ofFamily E = ofFamily L + ofFamily G :=
      ofFamily_shortExact f (fun x ↦ cokernel.π (f x)) (fun x ↦ cokernel.condition (f x))
        (fun x ↦ { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
                   mono_f := hf x
                   epi_g := inferInstanceAs (Epi (cokernel.π (f x))) })
    have hlt : totalDimension G < totalDimension E := by
      apply Finset.sum_lt_sum
      · intro x _
        exact Finset.sum_le_sum fun i _ ↦ finrank_cokernel_le (E := L x) (F := E x) (f x) i
      · refine ⟨s, Finset.mem_univ _, Finset.sum_lt_sum ?_ ?_⟩
        · exact fun i _ ↦ finrank_cokernel_le (E := L s) (F := E s) (f s) i
        · exact ⟨j, hj, finrank_cokernel_lt (E := L s) (F := E s) (f s) j (coordinateLine_nontrivial s j)⟩
    rw [hE]
    exact T.add_mem (hT s j) (ih _ (hlt.trans_eq hn) G rfl)

end

end HodgeConjecture.ResiduePerfectK0
