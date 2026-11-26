module

public import GaloisObstructionTheory.Hodge.Collision.ClopenDecomposition
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

@[expose] public section

/-!
# Complementary clopen covers in the small étale site

The products of an étale test scheme with the two clopen pieces are the
scheme-theoretic pullbacks of the two inclusions. The product projections
give a covering family whose mixed overlap is empty.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

variable {S U V : Scheme.{u}}

private theorem etaleProductIsPullback (W A : S.Etale) :
    IsPullback (prod.fst : W ⨯ A ⟶ W).left
      (prod.snd : W ⨯ A ⟶ A).left W.hom A.hom := by
  induction W using Scheme.Etale.rec with
  | mk X x hx =>
    induction A using Scheme.Etale.rec with
    | mk Y y hy =>
      exact IsPullback.of_isLimit (IsLimit.pullbackConeEquivBinaryFanInverse
        (isLimitOfHasBinaryProductOfPreservesLimit (Scheme.Etale.forget S) _ _))

/-- The restriction of a clopen inclusion to an étale test scheme is monic in
the small étale site. -/
theorem etaleProdSnd_mono (W : S.Etale) (i : U ⟶ S) [IsOpenImmersion i] :
    Mono (prod.snd : Scheme.Etale.mk i ⨯ W ⟶ W) := by
  have h : IsPullback (prod.fst : Scheme.Etale.mk i ⨯ W ⟶ Scheme.Etale.mk i).left
      (prod.snd : Scheme.Etale.mk i ⨯ W ⟶ W).left i W.hom :=
    etaleProductIsPullback (Scheme.Etale.mk i) W
  have : IsOpenImmersion (prod.snd : Scheme.Etale.mk i ⨯ W ⟶ W).left :=
    MorphismProperty.of_isPullback h inferInstance
  apply ((Scheme.Etale.forget S) ⋙ Over.forget S).mono_of_mono_map
  change Mono (prod.snd : Scheme.Etale.mk i ⨯ W ⟶ W).left
  infer_instance

private theorem etaleProdSnd_range (W : S.Etale) (i : U ⟶ S) [IsOpenImmersion i] :
    Set.range (prod.snd : Scheme.Etale.mk i ⨯ W ⟶ W).left = W.hom ⁻¹' Set.range i := by
  have h : IsPullback (prod.fst : Scheme.Etale.mk i ⨯ W ⟶ Scheme.Etale.mk i).left
      (prod.snd : Scheme.Etale.mk i ⨯ W ⟶ W).left i W.hom :=
    etaleProductIsPullback (Scheme.Etale.mk i) W
  have hsurj : Function.Surjective h.isoPullback.hom := h.isoPullback.hom.homeomorph.surjective
  rw [← h.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr hsurj, Set.image_univ]
  exact IsOpenImmersion.range_pullbackSnd i W.hom

variable (i : U ⟶ S) (j : V ⟶ S) [IsOpenImmersion i] [IsOpenImmersion j]

/-- The restrictions of two complementary open inclusions cover each étale
object. -/
theorem etaleClopenCover (hcompl : IsCompl (Set.range i) (Set.range j)) (W : S.Etale) :
    Sieve.ofArrows (pair (Scheme.Etale.mk i ⨯ W) (Scheme.Etale.mk j ⨯ W)).obj
        (BinaryCofan.mk (prod.snd : Scheme.Etale.mk i ⨯ W ⟶ W)
          (prod.snd : Scheme.Etale.mk j ⨯ W ⟶ W)).ι.app ∈ S.smallEtaleTopology W := by
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
  have hcov : Set.range i ∪ Set.range j = Set.univ := hcompl.sup_eq_top
  apply Set.eq_univ_of_forall
  intro w
  have hw : W.hom w ∈ Set.range i ∪ Set.range j := by
    rw [hcov]
    trivial
  rw [Set.mem_iUnion]
  rcases hw with hw | hw
  · refine ⟨⟨WalkingPair.left⟩, ?_⟩
    change w ∈ Set.range (prod.snd : Scheme.Etale.mk i ⨯ W ⟶ W).left
    rw [etaleProdSnd_range]
    exact hw
  · refine ⟨⟨WalkingPair.right⟩, ?_⟩
    change w ∈ Set.range (prod.snd : Scheme.Etale.mk j ⨯ W ⟶ W).left
    rw [etaleProdSnd_range]
    exact hw

private theorem etaleBotCover {W : S.Etale} [IsEmpty W.left] :
    (⊥ : Sieve W) ∈ S.smallEtaleTopology W := by
  let Y : Empty → S.Etale := Empty.elim
  let a : ∀ t, Y t ⟶ W := fun t ↦ t.elim
  have emptyCover : Sieve.ofArrows Y a ∈ S.smallEtaleTopology W :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff a).mpr (Set.eq_univ_of_forall isEmptyElim)
  have emptySieve : Sieve.ofArrows Y a = ⊥ := by
    rw [eq_bot_iff]
    rintro T g ⟨_, _, _, ⟨t⟩, _⟩
    exact t.elim
  simpa only [emptySieve] using emptyCover

/-- The mixed overlap of complementary open parts of an étale test scheme
has the empty covering sieve. -/
theorem etaleClopenCover_emptyOverlap
    (hcompl : IsCompl (Set.range i) (Set.range j)) (W : S.Etale) :
    let a : Scheme.Etale.mk i ⨯ W ⟶ W := prod.snd
    let b : Scheme.Etale.mk j ⨯ W ⟶ W := prod.snd
    (⊥ : Sieve (pullback a b)) ∈ S.smallEtaleTopology (pullback a b) := by
  dsimp only
  let a : Scheme.Etale.mk i ⨯ W ⟶ W := prod.snd
  let b : Scheme.Etale.mk j ⨯ W ⟶ W := prod.snd
  have hdisj : Disjoint (Set.range a.left) (Set.range b.left) := by
    change Disjoint (Set.range (prod.snd : Scheme.Etale.mk i ⨯ W ⟶ W).left)
      (Set.range (prod.snd : Scheme.Etale.mk j ⨯ W ⟶ W).left)
    rw [etaleProdSnd_range, etaleProdSnd_range]
    exact (hcompl.preimage W.hom).disjoint
  let : IsEmpty (pullback a b).left := ⟨fun z ↦ by
    have hcomp : (pullback.fst a b).left ≫ a.left = (pullback.snd a b).left ≫ b.left :=
      congrArg (fun f : pullback a b ⟶ W ↦ f.left) pullback.condition
    have e : a.left ((pullback.fst a b).left z) = b.left ((pullback.snd a b).left z) := by
      simpa only [Scheme.Hom.comp_apply] using
        congrArg (fun f : (pullback a b).left ⟶ W.left ↦ f z) hcomp
    exact Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, e.symm⟩⟩
  exact etaleBotCover

namespace CollisionSchemeDecomposition

variable {X Y : Scheme.{u}} {f : X ⟶ Y} (D : CollisionSchemeDecomposition f)

/-- The two component ranges of a collision decomposition are complementary. -/
theorem isCompl_range_inclusions :
    IsCompl (Set.range D.diagonalInclusion) (Set.range D.offDiagonalInclusion) := by
  rw [show D.diagonalInclusion = coprod.inl ≫ D.decomposition.inv from
    D.inl_decomposition_inv.symm, offDiagonalInclusion]
  simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have hInv : Function.LeftInverse D.decomposition.hom D.decomposition.inv := by
    intro x
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  have hHom : Function.RightInverse D.decomposition.hom D.decomposition.inv := by
    intro x
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  simp only [Set.image_eq_preimage_of_inverse hInv hHom]
  exact (isCompl_range_inl_inr X D.offDiagonal).preimage D.decomposition.hom

end CollisionSchemeDecomposition

end

end HodgeConjecture
