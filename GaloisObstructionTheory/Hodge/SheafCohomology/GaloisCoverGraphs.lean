module

public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionEtaleChart

@[expose] public section

/-!
# Graphs of a finite Galois cover

The self-product of the splitting field in the small étale site is covered
by the disjoint graphs of its field automorphisms. Its two projections
restrict to the automorphism and the identity on each graph.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CollisionIdeals
open scoped TensorProduct

noncomputable section

universe u

variable (K N : Type u) [Field K] [Field N] [Algebra K N]
  [FiniteDimensional K N] [IsGalois K N]

local notation "W" => splittingFieldEtaleObject K N
local notation "p" => affineCollisionMap K N
local notation "G" => (N ≃ₐ[K] N)

/-- The map of the small étale cover induced by a Galois automorphism. -/
def galoisCoverAutomorphism (σ : G) : W ⟶ W :=
  let x := affineAlgebraPointEquiv K N N σ.toAlgHom
  MorphismProperty.Over.homMk x.left (Over.w x)

@[simp]
theorem galoisCoverAutomorphism_left (σ : G) :
    (galoisCoverAutomorphism K N σ).left = Spec.map (CommRingCat.ofHom σ.toRingHom) :=
  rfl

/-- The graph of the automorphism, with the identity as second projection. -/
def galoisCoverGraph (σ : G) : W ⟶ W ⨯ W :=
  prod.lift (galoisCoverAutomorphism K N σ) (𝟙 W)

@[reassoc (attr := simp)]
theorem galoisCoverGraph_fst (σ : G) :
    galoisCoverGraph K N σ ≫ prod.fst = galoisCoverAutomorphism K N σ := by
  simp [galoisCoverGraph]

@[reassoc (attr := simp)]
theorem galoisCoverGraph_snd (σ : G) :
    galoisCoverGraph K N σ ≫ prod.snd = 𝟙 W := by
  simp [galoisCoverGraph]

private def galoisCoverEvaluation : N ⊗[K] N ≃ₐ[N] (G → N) := by
  have h : Function.Bijective (AlgEquiv.toAlgHom : G → N →ₐ[K] N) := by
    refine ⟨fun σ τ e ↦ AlgEquiv.ext (fun a ↦ AlgHom.congr_fun e a), ?_⟩
    intro f
    exact ⟨AlgEquiv.ofBijective f (f.normal_bijective K N N), rfl⟩
  exact baseChangeEvaluationEquiv AlgEquiv.toAlgHom h.injective
    ((Nat.card_congr (Equiv.ofBijective _ h)).trans
      (AlgHom.natCard_of_splits K N N (inferInstance : Normal K N).splits))

private def galoisCoverSplitIso :
    (∐ fun _ : G ↦ Spec (CommRingCat.of N)) ≅ pullback p p :=
  asIso (sigmaSpec (fun _ : G ↦ CommRingCat.of N)) ≪≫
    Scheme.Spec.mapIso (galoisCoverEvaluation K N).toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso K N N).symm

private def galoisCoverSection (σ : G) : Spec (CommRingCat.of N) ⟶ pullback p p :=
  Sigma.ι (fun _ : G ↦ Spec (CommRingCat.of N)) σ ≫ (galoisCoverSplitIso K N).hom

private def galoisCoverOpenCover : (pullback p p).OpenCover :=
  (sigmaOpenCover _).pushforwardIso (galoisCoverSplitIso K N).hom

private theorem galoisCoverOpenCover_f (σ : G) :
    (galoisCoverOpenCover K N).f σ = galoisCoverSection K N σ :=
  rfl

private theorem galoisCoverSection_spec (σ : G) :
    galoisCoverSection K N σ =
      Spec.map ((galoisCoverEvaluation K N).toRingEquiv.toCommRingCatIso.hom ≫
        CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ N) σ)) ≫
      (pullbackSpecIso K N N).inv := by
  simp only [galoisCoverSection, galoisCoverSplitIso, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, ι_sigmaSpec_assoc]
  rw [Spec.map_comp]
  rfl

private theorem galoisCoverSection_fst (σ : G) :
    galoisCoverSection K N σ ≫ pullback.fst p p = 𝟙 _ := by
  rw [galoisCoverSection_spec, Category.assoc]
  simp only [affineCollisionMap, pullbackSpecIso_inv_fst, ← Spec.map_comp]
  rw [← Spec.map_id, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro n
  change galoisCoverEvaluation K N (n ⊗ₜ[K] 1) σ = n
  simp [galoisCoverEvaluation]

private theorem galoisCoverSection_snd (σ : G) :
    galoisCoverSection K N σ ≫ pullback.snd p p = Spec.map (CommRingCat.ofHom σ.toRingHom) := by
  rw [galoisCoverSection_spec, Category.assoc]
  simp only [affineCollisionMap, pullbackSpecIso_inv_snd, ← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro n
  change galoisCoverEvaluation K N (1 ⊗ₜ[K] n) σ = σ n
  simp [galoisCoverEvaluation]

private def galoisCoverProductIso : (W ⨯ W).left ≅ pullback p p := by
  have h : IsPullback (prod.fst : W ⨯ W ⟶ W).left (prod.snd : W ⨯ W ⟶ W).left p p :=
    IsPullback.of_isLimit (IsLimit.pullbackConeEquivBinaryFanInverse
      (isLimitOfHasBinaryProductOfPreservesLimit (Scheme.Etale.forget (Spec (.of K))) _ _))
  exact h.isoPullback ≪≫ pullbackSymmetry _ _

private theorem galoisCoverGraph_comp_section (σ : G) :
    (galoisCoverGraph K N σ).left ≫ (galoisCoverProductIso K N).hom =
      galoisCoverSection K N σ := by
  have hfst : (galoisCoverGraph K N σ).left ≫ (prod.fst : W ⨯ W ⟶ W).left =
      (galoisCoverAutomorphism K N σ).left :=
    congrArg (fun a : W ⟶ W ↦ a.left) (galoisCoverGraph_fst K N σ)
  have hsnd : (galoisCoverGraph K N σ).left ≫ (prod.snd : W ⨯ W ⟶ W).left = 𝟙 (W).left :=
    congrArg (fun a : W ⟶ W ↦ a.left) (galoisCoverGraph_snd K N σ)
  apply pullback.hom_ext
  · simpa [galoisCoverProductIso, Category.assoc, galoisCoverSection_fst] using! hsnd
  · simpa [galoisCoverProductIso, Category.assoc, galoisCoverSection_snd] using! hfst

/-- Every Galois graph is an open immersion into the relative self-product. -/
theorem galoisCoverGraph_isOpenImmersion (σ : G) :
    IsOpenImmersion (galoisCoverGraph K N σ).left := by
  have : IsOpenImmersion ((galoisCoverGraph K N σ).left ≫ (galoisCoverProductIso K N).hom) := by
    rw [galoisCoverGraph_comp_section, ← galoisCoverOpenCover_f]
    infer_instance
  exact IsOpenImmersion.of_comp _ (galoisCoverProductIso K N).hom

private theorem galoisCoverGraph_range (σ : G) :
    Set.range (galoisCoverGraph K N σ).left =
      (galoisCoverProductIso K N).hom ⁻¹' Set.range (galoisCoverSection K N σ) := by
  rw [← galoisCoverGraph_comp_section, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have injective : Function.Injective (fun x : (W ⨯ W).left ↦ (galoisCoverProductIso K N).hom x) :=
    (galoisCoverProductIso K N).hom.homeomorph.injective
  exact (Set.preimage_image_eq _ injective).symm

/-- The Galois graphs cover the entire relative self-product. -/
theorem galoisCoverGraph_cover : (⋃ σ : G, Set.range (galoisCoverGraph K N σ).left) = Set.univ := by
  have h : (⋃ σ : G, Set.range (galoisCoverSection K N σ)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨σ, y, hy⟩ := (galoisCoverOpenCover K N).exists_eq x
    exact Set.mem_iUnion.mpr ⟨σ, y, hy⟩
  simp only [galoisCoverGraph_range, ← Set.preimage_iUnion, h, Set.preimage_univ]

/-- Distinct Galois graphs have disjoint ranges. -/
theorem galoisCoverGraph_disjoint :
    Pairwise (fun σ τ : G ↦ Disjoint
      (Set.range (galoisCoverGraph K N σ).left) (Set.range (galoisCoverGraph K N τ).left)) := by
  intro σ τ hστ
  rw [galoisCoverGraph_range, galoisCoverGraph_range]
  apply Disjoint.preimage
  simp only [galoisCoverSection, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  apply Set.disjoint_image_of_injective (galoisCoverSplitIso K N).hom.homeomorph.injective
  simpa only [Scheme.Hom.coe_opensRange] using
    TopologicalSpace.Opens.coe_disjoint.mpr
      (disjoint_opensRange_sigmaι (fun _ ↦ Spec (.of N)) σ τ hστ)

end

end HodgeConjecture
