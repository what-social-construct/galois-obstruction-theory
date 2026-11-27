module

public import GaloisObstructionTheory.Hodge.Correspondence.Examples.SplitSpanGeometry
public import GaloisObstructionTheory.Hodge.Correspondence.OrbitFiberCard
public import GaloisObstructionTheory.Hodge.Correspondence.SplitScalarExtension
public import GaloisObstructionTheory.Hodge.Cycles.FiniteFiberPullback
public import GaloisObstructionTheory.Hodge.Cycles.FinitePushforward

public section

/-!
# Finite pushforward after scalar extension

In compatible split presentations, the residue degree of a base point
over its image is the size of an orbit fiber over any chosen split
target point. This identifies the two cycle maps around the square.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitPointGeometry

open AlgebraicGeometry CategoryTheory CollisionIdeals SchemeCycles
open scoped TensorProduct

noncomputable section

universe u

/-- A map between split schemes has residue degree one at each source point. -/
theorem mapOfFunction_residueDegree (N S T : Type u) [Field N]
    [Finite S] [Finite T] (v : S → T) (x : scheme N S) :
    (mapOfFunction N v).residueDegree x = 1 := by
  obtain ⟨s, rfl⟩ := (labelEquivScheme N S).surjective x
  have h : (pointInclusion N S s ≫ mapOfFunction N v).residueDegree
      (default : PrimeSpectrum N) = 1 := by
    rw [pointInclusion_comp_mapOfFunction, residueDegree_of_isOpenImmersion]
  rw [residueDegree_comp, residueDegree_of_isOpenImmersion, one_mul] at h
  simpa only [labelEquivScheme_apply] using h

private theorem finsum_ones_on_subset {I : Type u} [Finite I] (P : I → Prop)
    [DecidablePred P] :
    (∑ᶠ i : I, if P i then (1 : ℚ) else 0) = (Nat.card {i : I // P i} : ℚ) := by
  classical
  let := Fintype.ofFinite {i : I // P i}
  calc
    _ = ∑ᶠ (i : I) (_ : P i), (1 : ℚ) := by
      apply finsum_congr
      intro i
      by_cases hi : P i <;> simp [hi]
    _ = ∑ᶠ i : {i : I // P i}, (1 : ℚ) :=
      (finsum_subtype_eq_finsum_cond (f := fun _ ↦ (1 : ℚ)) P).symm
    _ = _ := by rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]; simp

variable (K N A B S T : Type u) [Field K] [Field N] [CommRing A] [CommRing B]
  [Algebra K N] [Algebra K A] [Algebra K B] [Finite S] [Finite T]
  [FiniteDimensional K N] [IsGalois K N]
  [MulAction (N ≃ₐ[K] N) S] [MulAction (N ≃ₐ[K] N) T]

local notation "G" => (N ≃ₐ[K] N)
local notation "U" => Spec (CommRingCat.of B)
local notation "V" => Spec (CommRingCat.of A)

/-- On rational cycles, finite pushforward commutes with scalar extension
in compatible equivariant split presentations of the source and target. -/
theorem finitePushforward_splitScalarExtension
    (f : U ⟶ V) [IsFinite f]
    (hf : f ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) =
      Spec.map (CommRingCat.ofHom (algebraMap K B)))
    (v : S → T) (hv : ∀ (g : N ≃ₐ[K] N) (s : S), v (g • s) = g • v s)
    (evalU : S → B →ₐ[K] N) (evalV : T → A →ₐ[K] N)
    (heqU : ∀ (g : N ≃ₐ[K] N) s b, evalU (g • s) b = g (evalU s b))
    (heqV : ∀ (g : N ≃ₐ[K] N) t a, evalV (g • t) a = g (evalV t a))
    (splitU : N ⊗[K] B ≃ₐ[N] (S → N)) (splitV : N ⊗[K] A ≃ₐ[N] (T → N))
    (htmulU : ∀ (n : N) (b : B) (s : S), splitU (n ⊗ₜ[K] b) s = n * evalU s b)
    (htmulV : ∀ (n : N) (a : A) (t : T), splitV (n ⊗ₜ[K] a) t = n * evalV t a)
    (hSquare : mapOfFunction N v ≫ splitScalarExtensionProjection K N A T splitV =
      splitScalarExtensionProjection K N B S splitU ≫ f) :
    (finiteFiberPullback (splitScalarExtensionProjection K N A T splitV) ℚ).comp
      (finitePushforward f ℚ) =
    (finitePushforward (mapOfFunction N v) ℚ).comp
      (finiteFiberPullback (splitScalarExtensionProjection K N B S splitU) ℚ) := by
  classical
  let pU := splitScalarExtensionProjection K N B S splitU
  let pV := splitScalarExtensionProjection K N A T splitV
  let labU := labelEquivScheme N S
  let labV := labelEquivScheme N T
  let eU := galoisEquivariantEvaluationEquiv evalU heqU splitU htmulU
  let eV := galoisEquivariantEvaluationEquiv evalV heqV splitV htmulV
  let orbU := galoisPrimeSpectrumOrbitEquiv K N S eU
  let orbV := galoisPrimeSpectrumOrbitEquiv K N T eV
  let classU := Quotient.mk (MulAction.orbitRel G S)
  let classV := Quotient.mk (MulAction.orbitRel G T)
  have hpU (s : S) : orbU (pU (labU s)) = classU s :=
    splitScalarExtensionProjection_point K N B S evalU heqU splitU htmulU s
  have hpV (t : T) : orbV (pV (labV t)) = classV t :=
    splitScalarExtensionProjection_point K N A T evalV heqV splitV htmulV t
  have mapLab (s : S) : (mapOfFunction N v).base (labU s) = labV (v s) :=
    mapOfFunction_label N v s
  have hmap (s : S) : pV (labV (v s)) = f (pU (labU s)) := by
    have he := congrArg (fun m : scheme N S ⟶ V ↦ m.base (labU s)) hSquare
    change pV ((mapOfFunction N v).base (labU s)) = f (pU (labU s)) at he
    rw [mapLab] at he
    exact he
  have horbit (s r : S) : pU (labU r) = pU (labU s) ↔ r ∈ MulAction.orbit G s := by
    rw [← MulAction.orbitRel_apply]
    constructor
    · intro h
      apply Quotient.exact
      change classU r = classU s
      rw [← hpU r, ← hpU s, h]
    · intro h
      apply orbU.injective
      rw [hpU r, hpU s]
      exact Quotient.sound h
  have hdegree (s : S) :
      f.residueDegree (pU (labU s)) * Nat.card (MulAction.orbit G (v s)) =
        Nat.card (MulAction.orbit G s) := by
    have hU := galoisPrimeSpectrum_residueDegree_eq_card_orbit K N S eU s
      (pU (labU s)) (hpU s)
    have hV := galoisPrimeSpectrum_residueDegree_eq_card_orbit K N T eV (v s)
      (pV (labV (v s))) (hpV (v s))
    rw [hmap s] at hV
    rw [← hV, ← residueDegree_comp, hf]
    exact hU
  apply (Finsupp.basisSingleOne (R := ℚ)).ext
  intro W
  obtain ⟨x, rfl⟩ := (pointEquivIntegralClosedSubscheme U).surjective W
  have hx : ∃ s : S, pU (labU s) = x := by
    refine ⟨(orbU x).out, orbU.injective ?_⟩
    rw [hpU]
    exact Quotient.out_eq' (orbU x)
  obtain ⟨s, rfl⟩ := hx
  ext W'
  obtain ⟨y', rfl⟩ := (pointEquivIntegralClosedSubscheme (scheme N T)).surjective W'
  obtain ⟨t, rfl⟩ := labV.surjective y'
  let x := pU (labU s)
  let F := {z : scheme N S // (mapOfFunction N v).base z = labV t}
  let : Finite (scheme N S) := Finite.of_equiv S labU
  have hSupp (a b : U) : pointSupport U a = pointSupport U b ↔ a = b :=
    (pointEquivIntegralClosedSubscheme U).injective.eq_iff
  change finiteFiberPullback pV ℚ (finitePushforward f ℚ (fundamentalCycle ℚ
      (pointSupport U x))) (pointSupport (scheme N T) (labV t)) =
    finitePushforward (mapOfFunction N v) ℚ (finiteFiberPullback pU ℚ
      (fundamentalCycle ℚ (pointSupport U x))) (pointSupport (scheme N T) (labV t))
  rw [finiteFiberPullback_apply_pointSupport, finiteFiberMultiplicity_of_etale,
    Nat.cast_one, mul_one, finitePushforward_fundamentalCycle_point,
    finitePushforward_apply_pointSupport]
  simp_rw [mapOfFunction_residueDegree, Nat.cast_one, one_mul,
    finiteFiberPullback_apply_pointSupport, finiteFiberMultiplicity_of_etale,
    Nat.cast_one, mul_one, fundamentalCycle, Finsupp.single_apply, hSupp]
  rw [finsum_ones_on_subset (fun z : F ↦ x = pU z.val)]
  have hSuppV : pointSupport V (f x) = pointSupport V (pV (labV t)) ↔
      f x = pV (labV t) := (pointEquivIntegralClosedSubscheme V).injective.eq_iff
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  by_cases ht : f x = pV (labV t)
  · have ht' : t ∈ MulAction.orbit G (v s) := by
      apply MulAction.orbitRel_apply.mp
      apply Quotient.exact
      change classV t = classV (v s)
      rw [← hpV t, ← hpV (v s), hmap s, ht]
    let e : {z : F // x = pU z.val} ≃ {r : MulAction.orbit G s // v r.val = t} :=
      { toFun := fun z ↦
          ⟨⟨labU.symm z.val.val, (horbit s _).mp (by
              rw [Equiv.apply_symm_apply]
              exact z.property.symm)⟩,
            labV.injective (by
              rw [← mapLab, Equiv.apply_symm_apply]
              exact z.val.property)⟩
        invFun := fun r ↦
          ⟨⟨labU r.val.val, by rw [mapLab, r.property]⟩,
            ((horbit s _).mpr r.val.property).symm⟩
        left_inv := fun z ↦ Subtype.ext (Subtype.ext (labU.apply_symm_apply z.val.val))
        right_inv := fun r ↦ Subtype.ext (Subtype.ext (labU.symm_apply_apply r.val.val)) }
    haveI : Nonempty (MulAction.orbit G (v s)) :=
      ⟨⟨v s, MulAction.mem_orbit_self (v s)⟩⟩
    have hcard := orbitFiberCard_mul_card_orbit G v hv s t ht'
    have hdeg : f.residueDegree x = Nat.card {z : F // x = pU z.val} := by
      rw [Nat.card_congr e]
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos ((hdegree s).trans hcard.symm)
    simp [hSuppV, ht, hdeg, nsmul_eq_mul]
  · haveI : IsEmpty {z : F // x = pU z.val} := ⟨fun z ↦ by
      apply ht
      obtain ⟨r, hr⟩ := labU.surjective z.val.val
      have hm : labV (v r) = labV t := by
        rw [← mapLab, hr]
        exact z.val.property
      rw [z.property, ← hr, ← hmap r, hm]⟩
    simp [hSuppV, ht]

end

end HodgeConjecture.SplitPointGeometry
