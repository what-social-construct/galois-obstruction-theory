module

public import GaloisObstructionTheory.Hodge.Realization.Chow.NonsplitClopenAction
public import GaloisObstructionTheory.Hodge.Realization.Chow.ResidueEulerRank
public import GaloisObstructionTheory.Hodge.Realization.Chow.ResiduePerfectK0
public import GaloisObstructionTheory.Hodge.Realization.Chow.SplitEulerHomology

@[expose] public section

/-!
# The degree-zero Chern character over the fields of the closed points

On a finite discrete scheme the Euler ranks of complexes over the residue
fields define an additive map on virtual families. For finite étale schemes
over a field this is the pointwise presentation of the degree-zero Chern
character capped with the fundamental cycle. Its clopen square uses the
ordinary Chow pullback and pushforward along the same inclusion.
-/

set_option autoImplicit false

namespace HodgeConjecture.ResidueChernCharacter

open AlgebraicGeometry CategoryTheory ResidueEulerRank

noncomputable section

universe u

/-- The coefficient field attached to each scheme point. -/
abbrev residueFields (X : Scheme.{u}) (y : X) : Type u := X.residueField y

variable (X : Scheme.{u}) [DiscreteTopology X] [Finite X]

/-- Quasi-isomorphisms preserve the Euler cycle at every closed point. -/
theorem eulerRankClass_quasi {E F : Family X} (h : ResiduePerfectK0.QuasiRelated E F) :
    eulerRankClass X E = eulerRankClass X F := by
  apply chow_ext
  intro y
  obtain ⟨f, hf⟩ := h y
  simp only [eulerRankClass_coordinate,
    SplitEulerRank.eulerChar_eq_of_quasiIso (E := E y) (F := F y) f]

/-- The Euler cycle takes a mapping cone to the difference of the two cycles. -/
theorem eulerRankClass_cone {E F G : Family X} (h : ResiduePerfectK0.ConeTriple E F G) :
    eulerRankClass X G = eulerRankClass X F - eulerRankClass X E := by
  apply chow_ext
  intro y
  obtain ⟨f, ⟨i⟩⟩ := h y
  have hχ := SplitEulerRank.eulerChar_eq_of_quasiIso (E := G y)
    (F := SplitEulerRank.boundedCone (E := E y) (F := F y) f) i.hom
  rw [SplitEulerRank.eulerChar_boundedCone] at hχ
  simp only [map_sub, Pi.sub_apply, eulerRankClass_coordinate, hχ, Int.cast_sub]

/-- The degree-zero Chern cycle in the residue-field presentation. -/
def chernCharacterZero : ResiduePerfectK0.K0 (residueFields X) →+ OrdinaryZeroChow.Chow X :=
  ResiduePerfectK0.lift (eulerRankClass X) (eulerRankClass_quasi X) (eulerRankClass_cone X)

@[simp] theorem chernCharacterZero_ofFamily (E : Family X) :
    chernCharacterZero X (ResiduePerfectK0.ofFamily E) = eulerRankClass X E :=
  ResiduePerfectK0.lift_ofFamily ..

variable {X} {U : Scheme.{u}} (j : U ⟶ X) [IsFinite j] [IsOpenImmersion j]

/-- Restriction and extension by zero agree with geometric Chow push-pull on families. -/
theorem eulerRankClass_clopen (E : Family X) :
    eulerRankClass X (ResiduePerfectK0.restrictExtend (Set.range j) E) =
      OrdinaryZeroChow.clopenProjector j (eulerRankClass X E) := by
  apply chow_ext
  intro y
  rw [eulerRankClass_coordinate]
  have hj : coefficient X (OrdinaryZeroChow.clopenProjector j (eulerRankClass X E)) y =
      (Set.range j).indicator (coefficient X (eulerRankClass X E)) y :=
    OrdinaryZeroChow.clopenProjector_coefficient j _ y
  rw [hj]
  by_cases hy : y ∈ Set.range j <;> simp [ResiduePerfectK0.restrictExtend, Set.indicator, hy]

/-- The clopen square on every class in the residue-field Grothendieck group. -/
theorem chernCharacterZero_clopen (z : ResiduePerfectK0.K0 (residueFields X)) :
    chernCharacterZero X (ResiduePerfectK0.clopenProjector (residueFields X) (Set.range j) z) =
      OrdinaryZeroChow.clopenProjector j (chernCharacterZero X z) := by
  have h : (chernCharacterZero X).comp
      (ResiduePerfectK0.clopenProjector (residueFields X) (Set.range j)) =
      (OrdinaryZeroChow.clopenProjector j).toAddMonoidHom.comp (chernCharacterZero X) := by
    apply ResiduePerfectK0.hom_ext
    intro E
    simpa only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      ResiduePerfectK0.clopenProjector_ofFamily, chernCharacterZero_ofFamily] using
      eulerRankClass_clopen j E
  exact DFunLike.congr_fun h z

end

end HodgeConjecture.ResidueChernCharacter
