module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.Tactic.Abel

public section

/-!
# Contraction of continuous cochains with coinduced coefficients

On the augmented homogeneous resolution of a coinduced representation,
the first homotopy map restricts a function of two variables to the diagonal.
The successive maps are obtained by signed coinduction. The resulting
identity passes to invariants and proves exactness in positive degrees of
Mathlib's homogeneous continuous cochain complex.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open CategoryTheory CategoryTheory.Limits TopRep

universe u

noncomputable section

variable {R G : Type u} [Ring R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]

local notation "Q" => TopRep.coind₁Functor R G

/-- Restriction along the diagonal is a continuous equivariant map. -/
private def coinductionDiagonal (X : TopRep.{u} R G) : X.coind₁.coind₁ ⟶ X.coind₁ := by
  let Δ : C(G, G × G) := ⟨fun y ↦ (y, y), continuous_id.prodMk continuous_id⟩
  exact ConcreteCategory.ofHom (C := TopRep.{u} R G)
    { toContinuousLinearMap :=
        { toFun := fun c ↦ c.uncurry.comp Δ
          map_add' := fun _ _ ↦ ContinuousMap.ext (fun _ ↦ rfl)
          map_smul' := fun _ _ ↦ ContinuousMap.ext (fun _ ↦ rfl)
          cont := (ContinuousMap.continuous_precomp Δ).comp ContinuousMap.continuous_uncurry }
      isIntertwining' := fun _ ↦ ContinuousLinearMap.ext (fun _ ↦ ContinuousMap.ext (fun _ ↦ rfl)) }

/-- Inserting the coefficient variable as the last homogeneous variable,
with the sign alternating between degrees. -/
private def coindResolutionHomotopy (X : TopRep.{u} R G) :
    (n : ℕ) → resolutionX X.coind₁ (n + 1) ⟶ resolutionX X.coind₁ n
  | 0 => coinductionDiagonal X
  | n + 1 => -(Q).map (coindResolutionHomotopy X n)

private theorem coindResolutionHomotopy_succ (X : TopRep.{u} R G) (n : ℕ) :
    coindResolutionHomotopy X (n + 1) = -(Q).map (coindResolutionHomotopy X n) := rfl

private theorem coindResolutionHomotopy_zero_comp (X : TopRep.{u} R G) :
    d X.coind₁ 0 ≫ coindResolutionHomotopy X 0 = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro c
  exact ContinuousMap.ext (fun _ ↦ rfl)

private theorem coindResolutionHomotopy_identity (X : TopRep.{u} R G) (n : ℕ) :
    d X.coind₁ (n + 1) ≫ coindResolutionHomotopy X (n + 1) +
      coindResolutionHomotopy X n ≫ d X.coind₁ n = 𝟙 _ := by
  let Z := X.coind₁
  let h := coindResolutionHomotopy X
  let η : 𝟭 (TopRep.{u} R G) ⟶ Q := coind₁ι
  let ι (i : ℕ) : resolutionX Z i ⟶ resolutionX Z (i + 1) := η.app (resolutionX Z i)
  have hrec (i : ℕ) : d Z (i + 1) ≫ h (i + 1) + h i ≫ ι i =
      (Q).map (d Z i ≫ h i) := by
    have hη : h i ≫ ι i = ι (i + 1) ≫ (Q).map (h i) := η.naturality (h i)
    change (ι (i + 1) - (Q).map (d Z i)) ≫ (-(Q).map (h i)) + h i ≫ ι i = _
    rw [Preadditive.comp_neg, Preadditive.sub_comp, ← hη, ← (Q).map_comp (d Z i) (h i)]
    abel
  change d Z (n + 1) ≫ h (n + 1) + h n ≫ d Z n = 𝟙 _
  induction n with
  | zero =>
    exact (hrec 0).trans ((congrArg (fun f ↦ (Q).map f)
      (coindResolutionHomotopy_zero_comp X)).trans ((Q).map_id Z))
  | succ n ih =>
    have hneg : h (n + 1) ≫ (Q).map (d Z n) = -(Q).map (h n ≫ d Z n) := by
      dsimp only [h]
      rw [coindResolutionHomotopy_succ, Preadditive.neg_comp]
      exact congrArg Neg.neg ((Q).map_comp (h n) (d Z n)).symm
    calc
      d Z (n + 1 + 1) ≫ h (n + 1 + 1) + h (n + 1) ≫ d Z (n + 1) =
          (d Z (n + 1 + 1) ≫ h (n + 1 + 1) + h (n + 1) ≫ ι (n + 1)) +
            (Q).map (h n ≫ d Z n) := by
        change _ + h (n + 1) ≫ (ι (n + 1) - (Q).map (d Z n)) = _
        rw [Preadditive.comp_sub, hneg]
        abel
      _ = (Q).map (d Z (n + 1) ≫ h (n + 1)) + (Q).map (h n ≫ d Z n) :=
        congrArg (fun f ↦ f + (Q).map (h n ≫ d Z n)) (hrec (n + 1))
      _ = 𝟙 _ := ((Q).map_add).symm.trans
        ((congrArg (fun f ↦ (Q).map f) ih).trans ((Q).map_id _))

/-- The homotopy map from homogeneous degree `n + 1` to degree `n`. -/
def coindContinuousCochainHomotopy (X : TopRep.{u} R G) (n : ℕ) :
    (homogeneousCochains X.coind₁).X (n + 1) ⟶ (homogeneousCochains X.coind₁).X n :=
  (invariantsFunctor R G).map (coindResolutionHomotopy X (n + 1))

/-- The continuous equivariant contraction gives the identity after passing
to homogeneous cochains in positive degrees. -/
theorem coindContinuousCochainHomotopy_identity (X : TopRep.{u} R G) (n : ℕ) :
    (homogeneousCochains X.coind₁).d (n + 1) (n + 2) ≫ coindContinuousCochainHomotopy X (n + 1) +
      coindContinuousCochainHomotopy X n ≫ (homogeneousCochains X.coind₁).d n (n + 1) = 𝟙 _ := by
  rw [homogeneousCochains.d_eq, homogeneousCochains.d_eq]
  unfold coindContinuousCochainHomotopy
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_add, coindResolutionHomotopy_identity X (n + 1), CategoryTheory.Functor.map_id]
  rfl

/-- Continuous coinduction from the trivial group is acyclic in positive degrees
for the homogeneous continuous cochain complex. -/
theorem continuousCohomology_coind₁_isZero (X : TopRep.{u} R G) (n : ℕ) :
    IsZero (continuousCohomology (n + 1) X.coind₁) := by
  let C := homogeneousCochains X.coind₁
  let S := C.sc' n (n + 1) (n + 2)
  apply (C.exactAt_iff_isZero_homology (n + 1)).mp
  apply (C.exactAt_iff' n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n)
    (CochainComplex.next ℕ (n + 1))).mpr
  change S.Exact
  apply (S.exact_iff_epi_toCycles).mpr
  let h : S.X₂ ⟶ S.X₁ := coindContinuousCochainHomotopy X n
  let h' : S.X₃ ⟶ S.X₂ := coindContinuousCochainHomotopy X (n + 1)
  have hsplit : (S.iCycles ≫ h) ≫ S.toCycles = 𝟙 _ := by
    apply (cancel_mono S.iCycles).mp
    rw [Category.assoc, S.toCycles_i, Category.id_comp]
    have hi : S.g ≫ h' + h ≫ S.f = 𝟙 S.X₂ :=
      coindContinuousCochainHomotopy_identity X n
    have hh := congrArg (fun f ↦ S.iCycles ≫ f) hi
    simpa only [Preadditive.comp_add, ← Category.assoc, S.iCycles_g, zero_comp,
      zero_add, Category.comp_id] using hh
  exact epi_of_epi_fac hsplit

end

end HodgeConjecture
