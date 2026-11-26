module

public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleStalkRepresentation
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldGaloisNeighborhoods
public import GaloisObstructionTheory.Hodge.SheafCohomology.GaloisCoverGermAction
public import Mathlib.Topology.Algebra.MulAction

public section

/-!
# Continuity of the Galois action on geometric stalks

A stalk germ is represented on a finite Galois chart. The open subgroup
fixing the chart fixes the germ, giving continuity for the discrete topology.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

variable (K R : Type u) [Field K] [CommRing R]

local notation "Ω" => AlgebraicClosure K
local notation "S" => Spec (CommRingCat.of K)
local notation "J" => Scheme.smallEtaleTopology (S)
local notation "G" => Field.absoluteGaloisGroup K
local notation "Φ" => Scheme.pointSmallEtale (affineCollisionMap K (Ω))
local notation "Fiber" => GrothendieckTopology.Point.sheafFiber (A := ModuleCat R) (Φ)

private theorem galoisCoverAutomorphism_one (N : FiniteGaloisIntermediateField K (Ω)) :
    galoisCoverAutomorphism K N 1 = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  rw [galoisCoverAutomorphism_left]
  change Spec.map (𝟙 (CommRingCat.of N)) = 𝟙 _
  exact Spec.map_id _

/-- The subgroup fixing a chart fixes all germs represented on that chart. -/
theorem fieldEtaleStalkRepresentation_fixes_chart_germ (F : Sheaf J (ModuleCat.{u} R))
    (N : FiniteGaloisIntermediateField K (Ω)) (σ : (Ω) ≃ₐ[K] (Ω))
    (hσ : σ ∈ N.toIntermediateField.fixingSubgroup)
    (s : F.obj.obj (Opposite.op (splittingFieldEtaleObject K N))) :
    let germ := (Φ).toPresheafFiber (splittingFieldEtaleObject K N)
      (collisionSplitChartPoint K N (Ω)) F.obj s
    fieldEtaleStalkRepresentation K R F σ germ = germ := by
  have hr : AlgEquiv.restrictNormalHom N.toIntermediateField σ = 1 := by
    change σ ∈ (AlgEquiv.restrictNormalHom N.toIntermediateField).ker
    rwa [IntermediateField.restrictNormalHom_ker]
  have h := splittingFieldGermMap_galoisCoverAutomorphism K N (Ω) F σ
  rw [hr, galoisCoverAutomorphism_one, op_id,
    CategoryTheory.Functor.map_id F.obj, Category.id_comp] at h
  have hs := (ConcreteCategory.congr_hom h s).symm
  simp only [ConcreteCategory.comp_apply] at hs
  dsimp only
  rw [fieldEtaleStalkRepresentation_apply]
  exact hs

variable [TopologicalSpace R] [DiscreteTopology R]

/-- The action of the absolute Galois group on each actual geometric stalk
is continuous for the Krull topology and discrete coefficient topology. -/
theorem fieldEtaleStalk_action_continuous (F : Sheaf J (ModuleCat.{u} R)) :
    Continuous (fun pair : G × fieldEtaleStalkTopRepObj K R F ↦
      (fieldEtaleStalkTopRepObj K R F).ρ pair.1 pair.2) := by
  let M := fieldEtaleStalkTopRepObj K R F
  let ρ := M.ρ
  let : MulAction (G) M :=
    { smul := fun σ v ↦ ρ σ v
      one_smul := fun v ↦ DFunLike.congr_fun (map_one ρ) v
      mul_smul := fun σ τ v ↦ DFunLike.congr_fun (map_mul ρ σ τ) v }
  change Continuous (fun pair : G × M ↦ pair.1 • pair.2)
  apply (continuousSMul_iff_stabilizer_isOpen.mpr ?_).continuous_smul
  intro v
  obtain ⟨N, s, rfl⟩ := toPresheafFiber_exists_finiteGaloisChart K F.obj v
  apply Subgroup.isOpen_mono (H₁ := N.toIntermediateField.fixingSubgroup)
  · intro σ hσ
    change ρ σ _ = _
    rw [fieldEtaleStalkTopRepObj_action]
    exact fieldEtaleStalkRepresentation_fixes_chart_germ K R F N σ hσ s
  exact IntermediateField.fixingSubgroup_isOpen N.toIntermediateField

end

end HodgeConjecture
