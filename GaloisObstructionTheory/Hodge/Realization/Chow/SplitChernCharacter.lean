module

public import GaloisObstructionTheory.Hodge.Realization.Chow.SplitEulerCone
public import GaloisObstructionTheory.Hodge.Realization.Chow.SplitEulerHomology
public import GaloisObstructionTheory.Hodge.Realization.Chow.SplitPerfectK0

@[expose] public section

/-!
# The degree-zero Chern character of a finite split scheme

The Euler-rank cycle descends through the quasi-isomorphism and triangle
relations on families of perfect representatives. On the resulting group
the degree-zero Chern character intertwines the clopen projector with the
ordinary Chow operation of pullback and finite pushforward.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitPerfectK0

open CategoryTheory SplitEulerRank SplitPointGeometry SplitZeroCycles

noncomputable section

universe u

variable {K S : Type u} [Field K]

/-- Restricting to a set of points and extending by zero preserves quasi-isomorphisms. -/
theorem QuasiRelated.restrictExtend {E F : S → BoundedComplex K} (h : QuasiRelated E F)
    (D : Set S) : QuasiRelated (restrictExtend D E) (restrictExtend D F) :=
  ResiduePerfectK0.QuasiRelated.restrictExtend (k := fun _ : S ↦ K) h D

/-- Restricting to a set of points and extending by zero preserves cone triangles. -/
theorem ConeTriple.restrictExtend {E F G : S → BoundedComplex K} (h : ConeTriple E F G)
    (D : Set S) : ConeTriple (restrictExtend D E) (restrictExtend D F) (restrictExtend D G) :=
  ResiduePerfectK0.ConeTriple.restrictExtend (k := fun _ : S ↦ K) h D

variable (K)

/-- The clopen projector on virtual classes, induced by restriction and extension by zero. -/
def clopenProjector (D : Set S) : K0 K S →+ K0 K S :=
  ResiduePerfectK0.clopenProjector (fun _ : S ↦ K) D

@[simp] theorem clopenProjector_ofFamily (D : Set S) (E : S → BoundedComplex K) :
    clopenProjector K D (ofFamily E) = ofFamily (restrictExtend D E) :=
  ResiduePerfectK0.clopenProjector_ofFamily (fun _ : S ↦ K) D E

theorem clopenProjector_idempotent (D : Set S) :
    (clopenProjector K D).comp (clopenProjector K D) = clopenProjector K D :=
  ResiduePerfectK0.clopenProjector_idempotent (fun _ : S ↦ K) D

variable (S) [Fintype S]

/-- The pointwise Euler-rank class in ordinary rational Chow respects quasi-isomorphisms. -/
theorem eulerRankClass_quasi {E F : S → BoundedComplex K} (h : QuasiRelated E F) :
    eulerRankClass K S E = eulerRankClass K S F := by
  apply (ordinaryChowEquiv K S).injective
  apply (chowCoordinates K S ℚ).injective
  funext s
  obtain ⟨f, hf⟩ := h s
  simp only [eulerRankClass_coordinate, eulerChar_eq_of_quasiIso (E := E s) (F := F s) f]

/-- The Euler-rank class in ordinary rational Chow is additive in a cone triangle. -/
theorem eulerRankClass_cone {E F G : S → BoundedComplex K} (h : ConeTriple E F G) :
    eulerRankClass K S G = eulerRankClass K S F - eulerRankClass K S E := by
  classical
  choose f hi using h
  calc
    _ = eulerRankClass K S (fun s ↦ boundedCone (E := E s) (F := F s) (f s)) :=
      eulerRankClass_quasi K S (fun s ↦ ⟨(hi s).some.hom, inferInstance⟩)
    _ = _ := eulerRankClass_boundedCone K S E F f

/-- The degree-zero Chern character capped with the fundamental cycle of the split scheme. -/
def chernCharacterZero : K0 K S →+ OrdinaryZeroChow.Chow (scheme K S) :=
  lift (eulerRankClass K S) (eulerRankClass_quasi K S) (eulerRankClass_cone K S)

@[simp] theorem chernCharacterZero_ofFamily (E : S → BoundedComplex K) :
    chernCharacterZero K S (ofFamily E) = eulerRankClass K S E :=
  lift_ofFamily (eulerRankClass K S) (eulerRankClass_quasi K S) (eulerRankClass_cone K S) E

/-- Restriction and extension by zero commute with the degree-zero Chern character
on every virtual class. -/
theorem chernCharacterZero_clopen (D : Set S) (x : K0 K S) :
    chernCharacterZero K S (clopenProjector K D x) =
      ordinaryClopenProjector K D (chernCharacterZero K S x) := by
  have h : (chernCharacterZero K S).comp (clopenProjector K D) =
      (ordinaryClopenProjector K D).toAddMonoidHom.comp (chernCharacterZero K S) := by
    apply hom_ext
    intro E
    simpa only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      clopenProjector_ofFamily, chernCharacterZero_ofFamily] using eulerRankClass_restrictExtend K S D E
  exact DFunLike.congr_fun h x

/-- The two complementary clopen restrictions recover the original Chern cycle by addition. -/
theorem chernCharacterZero_clopen_add_compl (D : Set S) (x : K0 K S) :
    chernCharacterZero K S (clopenProjector K D x) +
      chernCharacterZero K S (clopenProjector K Dᶜ x) = chernCharacterZero K S x := by
  rw [chernCharacterZero_clopen, chernCharacterZero_clopen]
  apply (ordinaryChowEquiv K S).injective
  apply (chowCoordinates K S ℚ).injective
  funext s
  simp only [map_add, Pi.add_apply, chowCoordinates_ordinaryClopenProjector]
  by_cases hs : s ∈ D <;> simp [Set.indicator, hs]

end

end HodgeConjecture.SplitPerfectK0
