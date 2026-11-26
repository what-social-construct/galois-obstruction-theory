module

public import GaloisObstructionTheory.Hodge.SheafCohomology.ContinuousCoinductionAcyclicity
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleSkyscraperCoinduction
import all GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleStalkRepresentation

public section

/-!
# Acyclicity of injective étale sheaves for continuous cohomology

An injective étale module sheaf is a retract of the skyscraper sheaf at
the geometric point with coefficients in its stalk. Continuous cohomology
preserves the retraction, so vanishing for coinduced representations gives
vanishing for injective sheaves.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

variable (K R : Type u) [Field K] [CommRing R] [TopologicalSpace R] [DiscreteTopology R]

local notation "Ω" => AlgebraicClosure K
local notation "GalK" => Field.absoluteGaloisGroup K
local notation "J" => Scheme.smallEtaleTopology (Spec (CommRingCat.of K))
local notation "Φ" => Scheme.pointSmallEtale (affineCollisionMap K (AlgebraicClosure K))
local notation "Fiber" => GrothendieckTopology.Point.sheafFiber (A := ModuleCat R) (Φ)
local notation "Sky" => fieldEtaleSkyscraperSheaf K (Ω) R

/-- The stalk of the skyscraper sheaf as an object of the category of continuous
representations is isomorphic to the corresponding coinduced representation. -/
private def skyscraperRepresentationIso (M : ModuleCat.{u} R) :
    (fieldEtaleStalkTopRep K R).obj (Sky M) ≅ (fieldEtaleDiscreteTrivialRep K R M).coind₁ := by
  let e := fieldEtaleSkyscraperCoinductionEquiv K R M
  refine
    { hom := ConcreteCategory.ofHom (C := TopRep.{u} R (GalK)) e.toContIntertwiningMap
      inv := ConcreteCategory.ofHom (C := TopRep.{u} R (GalK)) e.symm.toContIntertwiningMap
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro a
    exact e.symm_apply_apply a
  · apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro a
    exact e.apply_symm_apply a

/-- The stalk of the skyscraper sheaf has vanishing positive continuous
cohomology for any coefficient module. -/
theorem fieldEtaleContinuousCohomology_isZero_succ_of_skyscraper (n : ℕ) (M : ModuleCat.{u} R) :
    IsZero ((fieldEtaleContinuousCohomology K R (n + 1)).obj (Sky M)) := by
  let V : TopRep.{u} R (GalK) := fieldEtaleDiscreteTrivialRep K R M
  have h : IsZero (continuousCohomology (n + 1) V.coind₁) :=
    continuousCohomology_coind₁_isZero (R := R) (G := GalK) V n
  let Hrep : TopRep.{u} R (GalK) ⥤ TopModuleCat.{u} R :=
    continuousCoefficientCochains R ⋙ HomologicalComplex.homologyFunctor _ (.up ℕ) (n + 1)
  exact h.of_iso (Hrep.mapIso (skyscraperRepresentationIso K R M))

/-- The continuous cohomology of the geometric stalk of an injective étale
module sheaf vanishes in every positive degree. -/
theorem fieldEtaleContinuousCohomology_isZero_succ_of_injective (n : ℕ)
    (F : Sheaf J (ModuleCat.{u} R)) [Injective F] :
    IsZero ((fieldEtaleContinuousCohomology K R (n + 1)).obj F) := by
  let M := (Fiber).obj F
  let H := fieldEtaleContinuousCohomology K R (n + 1)
  have hSky : IsZero (H.obj (Sky M)) :=
    fieldEtaleContinuousCohomology_isZero_succ_of_skyscraper K R n M
  let η : F ⟶ Sky M := (fieldEtaleSkyscraperAdjunction K (Ω) R).unit.app F
  let s : SplitMono η := fieldEtaleSkyscraperUnit_splitMono K (Ω) R F
  apply (IsZero.iff_id_eq_zero (H.obj F)).mpr
  rw [← H.map_id, ← s.id, H.map_comp, hSky.eq_of_tgt (H.map η) 0, zero_comp]

end

end HodgeConjecture
