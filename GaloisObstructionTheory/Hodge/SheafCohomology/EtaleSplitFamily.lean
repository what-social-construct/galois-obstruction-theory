module

public import GaloisObstructionTheory.Hodge.SheafCohomology.DisjointFamily
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.Over

public section

/-!
# Gluing along a split family in the small étale site

A family of disjoint open graphs covering a product stays disjoint and
covering after changing the second factor. On the site localized at the
first factor, restrictions along the graphs then form a product.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

variable {C : Type*} [Category C] [HasBinaryProducts C]

/-- Changing the base of a graph is a pullback. -/
theorem graphBaseChangeIsPullback {U W Z : C} (s : W ⟶ U) (z : Z ⟶ W) :
    IsPullback (prod.lift (z ≫ s) (𝟙 Z)) z (prod.map (𝟙 U) z)
      (prod.lift s (𝟙 W)) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by ext <;> simp)
    (fun c ↦ c.fst ≫ prod.snd) ?_ ?_ ?_)
  · intro c
    have h₁ := congrArg (fun a : c.pt ⟶ U ⨯ W ↦ a ≫ prod.fst) c.condition
    have h₂ := congrArg (fun a : c.pt ⟶ U ⨯ W ↦ a ≫ prod.snd) c.condition
    simp only [Category.assoc, prod.map_fst, prod.map_snd, Category.comp_id,
      prod.lift_fst, prod.lift_snd] at h₁ h₂
    apply prod.hom_ext
    · change ((c.fst ≫ prod.snd) ≫ prod.lift (z ≫ s) (𝟙 Z)) ≫ prod.fst = _
      simp only [Category.assoc, prod.lift_fst]
      calc
        c.fst ≫ prod.snd ≫ z ≫ s = (c.fst ≫ prod.snd ≫ z) ≫ s := by
          simp only [Category.assoc]
        _ = c.snd ≫ s := congrArg (fun k : c.pt ⟶ W ↦ k ≫ s) h₂
        _ = _ := h₁.symm
    · simp
  · intro c
    simpa using congrArg (fun a : c.pt ⟶ U ⨯ W ↦ a ≫ prod.snd) c.condition
  · intro c m h _
    simpa using congrArg (fun a : c.pt ⟶ U ⨯ Z ↦ a ≫ prod.snd) h

variable {S : Scheme} {U W Z : S.Etale}

/-- The graph as a map on the small étale site localized at its target. -/
def localizedGraph (s : W ⟶ U) : Over.mk s ⟶ (Over.star U).obj W :=
  (Over.forgetAdjStar U).unit.app (Over.mk s)

@[simp]
theorem localizedGraph_left (s : W ⟶ U) : (localizedGraph s).left = prod.lift s (𝟙 W) :=
  Over.forgetAdjStar_unit_app_left U (Over.mk s)

private theorem graphBaseChangeIsPullback_scheme (s : W ⟶ U) (z : Z ⟶ W) :
    IsPullback (prod.lift (z ≫ s) (𝟙 Z)).left z.left (prod.map (𝟙 U) z).left
      (prod.lift s (𝟙 W)).left :=
  (graphBaseChangeIsPullback s z).map (Scheme.Etale.forget S ⋙ Over.forget S)

private theorem graph_baseChange_range (s : W ⟶ U) (z : Z ⟶ W)
    [IsOpenImmersion (prod.lift s (𝟙 W)).left] :
    Set.range (prod.lift (z ≫ s) (𝟙 Z)).left =
      (prod.map (𝟙 U) z).left ⁻¹' Set.range (prod.lift s (𝟙 W)).left := by
  have h := graphBaseChangeIsPullback_scheme s z
  have hsurj : Function.Surjective h.isoPullback.hom := h.isoPullback.hom.homeomorph.surjective
  rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr hsurj, Set.image_univ]
  exact IsOpenImmersion.range_pullbackFst _ _

/-- The empty family covers an empty small étale test scheme. -/
theorem etaleEmptyCover {V : S.Etale} [IsEmpty V.left] :
    (⊥ : Sieve V) ∈ S.smallEtaleTopology V := by
  let objects : Empty → S.Etale := Empty.elim
  let arrows : ∀ i, objects i ⟶ V := fun i ↦ i.elim
  have hcover : Sieve.ofArrows objects arrows ∈ S.smallEtaleTopology V :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff arrows).mpr (Set.eq_univ_of_forall isEmptyElim)
  have hbot : Sieve.ofArrows objects arrows = ⊥ := by
    rw [eq_bot_iff]
    rintro T g ⟨_, _, _, ⟨i⟩, _⟩
    exact i.elim
  simpa only [hbot] using hcover

variable {ι : Type*} {D : Type*} [Category D]

/-- After changing the second factor, a disjoint covering family of open
graphs gives a limiting restriction fan on the localized site. -/
def isLimitSheafFanOfEtaleSplitFamily
    (s : ι → (W ⟶ U)) [∀ i, IsOpenImmersion (prod.lift (s i) (𝟙 W)).left]
    (hcover : (⋃ i, Set.range (prod.lift (s i) (𝟙 W)).left) = Set.univ)
    (hdisjoint : Pairwise (fun i j ↦
      Disjoint (Set.range (prod.lift (s i) (𝟙 W)).left)
        (Set.range (prod.lift (s j) (𝟙 W)).left)))
    (z : Z ⟶ W) (F : Sheaf (S.smallEtaleTopology.over U) D) :
    IsLimit (Fan.mk (F.obj.obj (op ((Over.star U).obj Z)))
      (fun i ↦ F.obj.map (localizedGraph (z ≫ s i)).op)) := by
  let a (i : ι) : Over.mk (z ≫ s i) ⟶ (Over.star U).obj Z := localizedGraph (z ≫ s i)
  have hrange (i : ι) : Set.range (a i).left.left =
      (prod.map (𝟙 U) z).left ⁻¹' Set.range (prod.lift (s i) (𝟙 W)).left := calc
    Set.range (a i).left.left = Set.range (prod.lift (z ≫ s i) (𝟙 Z)).left :=
      congrArg (fun f : Z ⟶ U ⨯ Z ↦ Set.range f.left) (localizedGraph_left (z ≫ s i))
    _ = _ := graph_baseChange_range (s i) z
  letI (i : ι) : Mono (a i) := by
    have : IsOpenImmersion (a i).left.left := by
      simp only [a, localizedGraph_left]
      exact MorphismProperty.of_isPullback (graphBaseChangeIsPullback_scheme (s i) z).flip
        (inferInstance : IsOpenImmersion _)
    apply (Over.forget U ⋙ Scheme.Etale.forget S ⋙ Over.forget S).mono_of_mono_map
    change Mono (a i).left.left
    infer_instance
  refine isLimitSheafFanOfDisjointFamily _ F a ?_ ?_
  · rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
    simp only [hrange, ← Set.preimage_iUnion, hcover, Set.preimage_univ]
  · intro i j hij
    have hd : Disjoint (Set.range (a i).left.left) (Set.range (a j).left.left) := by
      rw [hrange, hrange]
      exact (hdisjoint hij).preimage _
    let V := pullback (a i) (a j)
    let : IsEmpty V.left.left := ⟨fun x ↦ by
      have h : (pullback.fst (a i) (a j)).left.left ≫ (a i).left.left =
          (pullback.snd (a i) (a j)).left.left ≫ (a j).left.left :=
        congrArg (fun f : V ⟶ (Over.star U).obj Z ↦ f.left.left) pullback.condition
      have hx := congrArg (fun f : V.left.left ⟶ (U ⨯ Z).left ↦ f x) h
      simp only [Scheme.Hom.comp_apply] at hx
      exact Set.disjoint_left.mp hd ⟨_, rfl⟩ ⟨_, hx.symm⟩⟩
    rw [GrothendieckTopology.mem_over_iff, map_bot]
    exact etaleEmptyCover

end

end HodgeConjecture
