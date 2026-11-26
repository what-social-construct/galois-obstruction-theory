module

public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleContinuousExactness
public import Mathlib.Algebra.Category.ModuleCat.Colimits
import all GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleContinuousExactness

public section

/-!
# Dimension shifting for continuous cohomology of geometric stalks

The connecting maps on underlying abelian groups are induced by the short
exact sequence of continuous cochain complexes. A connecting map exhibits
a cokernel if the middle sheaf has vanishing cohomology in its target degree.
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
local notation "Sh" => Sheaf J (ModuleCat R)
local notation "U" => forget₂ (ModuleCat R) AddCommGrpCat
local notation "H[" n "]" =>
  (fieldEtaleContinuousCohomology K R n ⋙ forget₂ (TopModuleCat R) (ModuleCat R))

/-- The underlying abelian groups of continuous cohomology of the geometric stalk. -/
abbrev fieldContinuousAbelianCohomology (n : ℕ) :
    Sheaf J (ModuleCat.{u} R) ⥤ AddCommGrpCat.{u} :=
  fieldEtaleContinuousCohomology K R n ⋙ (forget₂ (TopModuleCat R) (ModuleCat R) ⋙ U)

local notation "A[" n "]" => fieldContinuousAbelianCohomology K R n

/-- The continuous cohomology connecting map on underlying abelian groups. -/
def fieldContinuousAbelianConnecting (S : ShortComplex Sh) (h : S.ShortExact) (n : ℕ) :
    (A[n]).obj S.X₃ ⟶ (A[n + 1]).obj S.X₁ :=
  (U).map (fieldEtaleContinuousConnecting K R S h n)

/-- Connecting maps on underlying abelian groups are natural in the short exact sequence. -/
theorem fieldContinuousAbelianConnecting_naturality {S T : ShortComplex Sh} (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (n : ℕ) :
    fieldContinuousAbelianConnecting K R S hS n ≫ (A[n + 1]).map φ.τ₁ =
      (A[n]).map φ.τ₃ ≫ fieldContinuousAbelianConnecting K R T hT n := by
  change (U).map (fieldEtaleContinuousConnecting K R S hS n) ≫ (U).map ((H[n + 1]).map φ.τ₁) =
    (U).map ((H[n]).map φ.τ₃) ≫ (U).map (fieldEtaleContinuousConnecting K R T hT n)
  rw [← (U).map_comp, ← (U).map_comp, fieldEtaleContinuousConnecting_naturality]

private theorem fieldContinuousModule_map_comp_connecting (S : ShortComplex Sh)
    (h : S.ShortExact) (n : ℕ) :
    (H[n]).map S.g ≫ fieldEtaleContinuousConnecting K R S h n = 0 := by
  let e := fieldEtaleContinuousModuleCohomologyIso K R
  let C := fieldEtaleContinuousModuleCochains K R
  let d := (fieldEtaleContinuousModuleCochains_shortExact K R S h).δ n (n + 1) rfl
  let M := C ⋙ HomologicalComplex.homologyFunctor _ (.up ℕ) n
  have hn : (M).map S.g ≫ d = 0 :=
    (fieldEtaleContinuousModuleCochains_shortExact K R S h).comp_δ n (n + 1) rfl
  change (H[n]).map S.g ≫ (e n).inv.app S.X₃ ≫ d ≫ (e (n + 1)).hom.app S.X₁ = 0
  rw [(e n).inv.naturality_assoc S.g, reassoc_of% hn, zero_comp, comp_zero]

/-- The map to the quotient followed by its continuous connecting map is zero. -/
theorem fieldContinuousAbelian_map_comp_connecting (S : ShortComplex Sh)
    (h : S.ShortExact) (n : ℕ) :
    (A[n]).map S.g ≫ fieldContinuousAbelianConnecting K R S h n = 0 := by
  change (U).map ((H[n]).map S.g) ≫ (U).map (fieldEtaleContinuousConnecting K R S h n) = 0
  rw [← (U).map_comp, fieldContinuousModule_map_comp_connecting, (U).map_zero]

private def continuousModuleConnectingSegment (S : ShortComplex Sh) (h : S.ShortExact) (n : ℕ) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk _ _ (fieldContinuousModule_map_comp_connecting K R S h n)

private theorem continuousModuleConnectingSegment_exact (S : ShortComplex Sh)
    (h : S.ShortExact) (n : ℕ) : (continuousModuleConnectingSegment K R S h n).Exact := by
  let e := fieldEtaleContinuousModuleCohomologyIso K R
  let hC := fieldEtaleContinuousModuleCochains_shortExact K R S h
  let d := hC.δ n (n + 1) rfl
  let native := ShortComplex.mk _ _ (hC.comp_δ n (n + 1) rfl)
  let target := continuousModuleConnectingSegment K R S h n
  apply ShortComplex.exact_of_iso (S₁ := native) (S₂ := target) _ (hC.homology_exact₃ n (n + 1) rfl)
  refine ShortComplex.isoMk ((e n).app S.X₂) ((e n).app S.X₃) ((e (n + 1)).app S.X₁) ?_ ?_
  · exact ((e n).hom.naturality S.g).symm
  · change ((e n).app S.X₃).hom ≫ ((e n).app S.X₃).inv ≫ d ≫ (e (n + 1)).hom.app S.X₁ =
      d ≫ (e (n + 1)).hom.app S.X₁
    rw [Iso.hom_inv_id_assoc]

private theorem continuousNativeCohomology_isZero (F : Sh) (n : ℕ)
    (h : IsZero ((A[n]).obj F)) :
    IsZero (((fieldEtaleContinuousModuleCochains K R).obj F).homology n) := by
  let M := ((fieldEtaleContinuousModuleCochains K R).obj F).homology n
  have hM : IsZero ((U).obj M) := h.of_iso ((U).mapIso ((fieldEtaleContinuousModuleCohomologyIso K R n).app F))
  apply (IsZero.iff_id_eq_zero M).mpr
  apply (U).map_injective
  rw [(U).map_id, (U).map_zero]
  exact (IsZero.iff_id_eq_zero ((U).obj M)).mp hM

/-- If the middle sheaf has trivial continuous cohomology in both adjacent
degrees, its connecting map is an isomorphism. -/
theorem fieldContinuousAbelianConnecting_isIso (S : ShortComplex Sh) (h : S.ShortExact)
    (n : ℕ) (hi : IsZero ((A[n]).obj S.X₂)) (hj : IsZero ((A[n + 1]).obj S.X₂)) :
    IsIso (fieldContinuousAbelianConnecting K R S h n) := by
  let hC := fieldEtaleContinuousModuleCochains_shortExact K R S h
  have : IsIso (hC.δ n (n + 1) rfl) := hC.isIso_δ n (n + 1) rfl
    (continuousNativeCohomology_isZero K R S.X₂ n hi)
    (continuousNativeCohomology_isZero K R S.X₂ (n + 1) hj)
  unfold fieldContinuousAbelianConnecting fieldEtaleContinuousConnecting
  infer_instance

/-- When the middle sheaf has trivial continuous cohomology in degree `n + 1`,
the connecting map exhibits degree `n + 1` of the first sheaf as the cokernel
of the map from the middle sheaf to the quotient in degree `n`. -/
def fieldContinuousAbelianConnecting_cokernel (S : ShortComplex Sh) (h : S.ShortExact)
    (n : ℕ) (h₂ : IsZero ((A[n + 1]).obj S.X₂)) :
    IsColimit (CokernelCofork.ofπ (fieldContinuousAbelianConnecting K R S h n)
      (fieldContinuousAbelian_map_comp_connecting K R S h n)) := by
  let B := continuousModuleConnectingSegment K R S h n
  let hC := fieldEtaleContinuousModuleCochains_shortExact K R S h
  have : Epi (hC.δ n (n + 1) rfl) :=
    hC.epi_δ n (n + 1) rfl (continuousNativeCohomology_isZero K R S.X₂ (n + 1) h₂)
  have : Epi B.g := by
    change Epi (fieldEtaleContinuousConnecting K R S h n)
    unfold fieldEtaleContinuousConnecting
    infer_instance
  have : Epi ((B.map (U)).g) := by
    change Epi ((U).map B.g)
    infer_instance
  have hB : (B.map (U)).Exact :=
    (continuousModuleConnectingSegment_exact K R S h n).map (U)
  exact hB.gIsCokernel

end

end HodgeConjecture
