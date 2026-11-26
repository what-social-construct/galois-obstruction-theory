module

public import GaloisObstructionTheory.Hodge.SheafCohomology.AbsoluteGaloisCompactness
public import GaloisObstructionTheory.Hodge.SheafCohomology.ContinuousCochainExactness
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleStalkContinuity
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import all GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleStalkRepresentation

public section

/-!
# Short exact sequences of continuous cochains of geometric stalks

The geometric stalk is exact. The action on the discrete stalk is jointly
continuous, so the exactness theorem for homogeneous cochains applies.
This gives short exact sequences in the abelian category of module complexes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

variable (K R : Type u) [Field K] [CommRing R] [TopologicalSpace R] [DiscreteTopology R]

local notation "J" => Scheme.smallEtaleTopology (Spec (CommRingCat.of K))
local notation "Φ" => Scheme.pointSmallEtale (affineCollisionMap K (AlgebraicClosure K))
local notation "Fiber" => GrothendieckTopology.Point.sheafFiber (A := ModuleCat R) (Φ)
local notation "forgetTopology" => forget₂ (TopModuleCat R) (ModuleCat R)

instance : (fieldEtaleStalkTopRep K R).PreservesZeroMorphisms where
  map_zero F F' := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro v
    exact ConcreteCategory.congr_hom ((Fiber).map_zero F F') v

/-- The continuous cochain complex of the geometric stalk, in the abelian
category of modules after forgetting the cochain-space topologies. -/
def fieldEtaleContinuousModuleCochains :
    Sheaf J (ModuleCat.{u} R) ⥤ CochainComplex (ModuleCat.{u} R) ℕ :=
  fieldEtaleContinuousCochains K R ⋙ (forgetTopology).mapHomologicalComplex (.up ℕ)

instance : (fieldEtaleContinuousModuleCochains K R).PreservesZeroMorphisms := by
  unfold fieldEtaleContinuousModuleCochains fieldEtaleContinuousCochains
  infer_instance

/-- Taking cohomology of the underlying module complex gives the underlying
module of the existing continuous cohomology, naturally in the sheaf. -/
def fieldEtaleContinuousModuleCohomologyIso (n : ℕ) :
    fieldEtaleContinuousModuleCochains K R ⋙ HomologicalComplex.homologyFunctor _ (.up ℕ) n ≅
      fieldEtaleContinuousCohomology K R n ⋙ (forgetTopology) := by
  let C := fieldEtaleContinuousCochains K R
  let sc := HomologicalComplex.shortComplexFunctor (TopModuleCat.{u} R) (.up ℕ) n
  refine NatIso.ofComponents (fun F ↦ ((C.obj F).sc n).mapHomologyIso (forgetTopology)) ?_
  intro F F' a
  exact ShortComplex.mapHomologyIso_hom_naturality (sc.map (C.map a)) (forgetTopology)

/-- Continuous cochains of actual geometric stalks take short exact
sequences of étale module sheaves to short exact sequences of complexes. -/
theorem fieldEtaleContinuousModuleCochains_shortExact
    (S : ShortComplex (Sheaf J (ModuleCat.{u} R))) (h : S.ShortExact) :
    (S.map (fieldEtaleContinuousModuleCochains K R)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let Sₙ := (S.map (fieldEtaleContinuousModuleCochains K R)).map
    (HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) n)
  change Sₙ.ShortExact
  have hstalk := h.map_of_exact (Fiber)
  have hpair : Function.Exact (S.map (Fiber)).f (S.map (Fiber)).g :=
    LinearMap.exact_iff.mpr hstalk.exact.moduleCat_range_eq_ker.symm
  let f := (fieldEtaleStalkTopRep K R).map S.f
  let g := (fieldEtaleStalkTopRep K R).map S.g
  have hcochains : Function.Injective Sₙ.f ∧ Function.Exact Sₙ.f Sₙ.g ∧ Function.Surjective Sₙ.g :=
    continuousCochain_maps_shortExact
      (fieldEtaleStalk_action_continuous K R S.X₁)
      (fieldEtaleStalk_action_continuous K R S.X₂)
      (fieldEtaleStalk_action_continuous K R S.X₃)
      f g hstalk.moduleCat_injective_f hpair hstalk.moduleCat_surjective_g n
  exact ShortComplex.ShortExact.mk'
    (Sₙ.moduleCat_exact_iff.mpr fun y hy ↦ (hcochains.2.1 y).mp hy)
    ((ModuleCat.mono_iff_injective _).mpr hcochains.1)
    ((ModuleCat.epi_iff_surjective _).mpr hcochains.2.2)

local notation "H[" n "]" => (fieldEtaleContinuousCohomology K R n ⋙ (forgetTopology))

/-- The connecting map on the underlying modules of continuous cohomology. -/
def fieldEtaleContinuousConnecting (S : ShortComplex (Sheaf J (ModuleCat.{u} R)))
    (h : S.ShortExact) (n : ℕ) : (H[n]).obj S.X₃ ⟶ (H[n + 1]).obj S.X₁ :=
  (fieldEtaleContinuousModuleCohomologyIso K R n).inv.app S.X₃ ≫
    (fieldEtaleContinuousModuleCochains_shortExact K R S h).δ n (n + 1) rfl ≫
    (fieldEtaleContinuousModuleCohomologyIso K R (n + 1)).hom.app S.X₁

/-- Connecting maps commute with morphisms of short exact sequences. -/
theorem fieldEtaleContinuousConnecting_naturality
    {S T : ShortComplex (Sheaf J (ModuleCat.{u} R))} (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (n : ℕ) :
    fieldEtaleContinuousConnecting K R S hS n ≫ (H[n + 1]).map φ.τ₁ =
      (H[n]).map φ.τ₃ ≫ fieldEtaleContinuousConnecting K R T hT n := by
  let C := fieldEtaleContinuousModuleCochains K R
  let e := fieldEtaleContinuousModuleCohomologyIso K R
  let M (i : ℕ) := C ⋙ HomologicalComplex.homologyFunctor _ (.up ℕ) i
  let dS := (fieldEtaleContinuousModuleCochains_shortExact K R S hS).δ n (n + 1) rfl
  let dT := (fieldEtaleContinuousModuleCochains_shortExact K R T hT).δ n (n + 1) rfl
  have hδ := HomologicalComplex.HomologySequence.δ_naturality_assoc
    (C.mapShortComplex.map φ) (fieldEtaleContinuousModuleCochains_shortExact K R S hS)
    (fieldEtaleContinuousModuleCochains_shortExact K R T hT) n (n + 1) rfl
    ((e (n + 1)).hom.app T.X₁)
  change dS ≫ (M (n + 1)).map φ.τ₁ ≫ (e (n + 1)).hom.app T.X₁ =
    (M n).map φ.τ₃ ≫ dT ≫ (e (n + 1)).hom.app T.X₁ at hδ
  unfold fieldEtaleContinuousConnecting
  simp only [Category.assoc]
  rw [← (e (n + 1)).hom.naturality, hδ]
  rw [← (e n).inv.naturality_assoc φ.τ₃]

end

end HodgeConjecture
