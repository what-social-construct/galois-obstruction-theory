module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleStalkAction
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

public section

/-!
# The geometric stalk as a representation

The action is the action on germs induced by automorphisms of the algebraic
closure. Taking the stalk is functorial in the sheaf, and the resulting
equivariant maps act on homogeneous continuous cochains.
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
local notation "act" => affineEtaleStalkAction K (Ω) (ModuleCat R)

/-- The linear representation underlying the action on geometric stalk germs. -/
def fieldEtaleStalkRepresentation (F : Sheaf J (ModuleCat.{u} R)) :
    Representation R (G) (↑((Fiber).obj F) : Type u) where
  toFun σ := (((act) σ).asHom.app F).hom
  map_one' := by
    have h := (act).map_one
    change ((act) (1 : (Ω) ≃ₐ[K] (Ω))) = 1 at h
    change (((act) (1 : (Ω) ≃ₐ[K] (Ω))).asHom.app F).hom = 1
    rw [h]
    rfl
  map_mul' σ τ := by
    change (((act) (σ * τ)).asHom.app F).hom = _
    rw [(act).map_mul]
    rfl

@[simp]
theorem fieldEtaleStalkRepresentation_apply (F : Sheaf J (ModuleCat.{u} R))
    (σ : G) (v : (Fiber).obj F) :
    fieldEtaleStalkRepresentation K R F σ v = ((act) σ).asHom.app F v := by
  rfl

/-- A sheaf morphism commutes with the Galois action on the stalks. -/
theorem fieldEtaleStalkRepresentation_naturality {F F' : Sheaf J (ModuleCat.{u} R)}
    (a : F ⟶ F') (σ : G) (v : (Fiber).obj F) :
    (Fiber).map a (fieldEtaleStalkRepresentation K R F σ v) =
      fieldEtaleStalkRepresentation K R F' σ ((Fiber).map a v) := by
  exact (ConcreteCategory.congr_hom (((act) σ).asHom.naturality a) v).symm

variable [TopologicalSpace R] [DiscreteTopology R]

/-- Equip the actual geometric stalk with the discrete topology. -/
@[expose] def fieldEtaleStalkTopRepObj (F : Sheaf J (ModuleCat.{u} R)) : TopRep.{u} R (G) := by
  letI : TopologicalSpace (↑((Fiber).obj F) : Type u) := ⊥
  letI : DiscreteTopology (↑((Fiber).obj F) : Type u) := ⟨rfl⟩
  letI : IsTopologicalAddGroup (↑((Fiber).obj F) : Type u) :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  letI : ContinuousSMul R (↑((Fiber).obj F) : Type u) := ⟨continuous_of_discreteTopology⟩
  exact TopRep.of (ContRepresentation.ofMonoidHom
    { toFun := fun σ ↦ ⟨fieldEtaleStalkRepresentation K R F σ, continuous_of_discreteTopology⟩
      map_one' := by ext v; exact DFunLike.congr_fun (map_one (fieldEtaleStalkRepresentation K R F)) v
      map_mul' := by
        intro σ τ
        ext v
        exact DFunLike.congr_fun (map_mul (fieldEtaleStalkRepresentation K R F) σ τ) v })

instance (F : Sheaf J (ModuleCat.{u} R)) : DiscreteTopology (fieldEtaleStalkTopRepObj K R F) := by
  refine ⟨?_⟩
  rfl

@[simp]
theorem fieldEtaleStalkTopRepObj_action (F : Sheaf J (ModuleCat.{u} R)) (σ : G)
    (v : fieldEtaleStalkTopRepObj K R F) :
    (fieldEtaleStalkTopRepObj K R F).ρ σ v = fieldEtaleStalkRepresentation K R F σ v := by
  rfl

/-- The actual geometric stalk sheaf functor with its automorphism action. -/
def fieldEtaleStalkTopRep : Sheaf J (ModuleCat.{u} R) ⥤ TopRep.{u} R (G) where
  obj := fieldEtaleStalkTopRepObj K R
  map a := ConcreteCategory.ofHom (C := TopRep.{u} R (G))
    { toContinuousLinearMap := ⟨((Fiber).map a).hom, continuous_of_discreteTopology⟩
      isIntertwining' := fun σ ↦ by
        ext v
        exact fieldEtaleStalkRepresentation_naturality K R a σ v }
  map_id F := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro v
    exact ConcreteCategory.congr_hom ((Fiber).map_id F) v
  map_comp a b := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro v
    exact ConcreteCategory.congr_hom ((Fiber).map_comp a b) v

variable {G₀ : Type u} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]

/-- Continuous cochains as a functor of the coefficient representation. -/
def continuousCoefficientCochains : TopRep.{u} R G₀ ⥤ CochainComplex (TopModuleCat.{u} R) ℕ where
  obj := TopRep.homogeneousCochains
  map {V W} f := ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G₀) (X := V) (Y := W) f
  map_id V := ContinuousCohomology.cochainsMap_id V
  map_comp {V W U} f g :=
    ContinuousCohomology.cochainsMap_comp (ContinuousMonoidHom.id G₀) (ContinuousMonoidHom.id G₀)
      (X := V) (Y := W) (Z := U) f g

/-- A sheaf morphism acts on the homogeneous cochains of its stalk. -/
def fieldEtaleContinuousCochains :
    Sheaf J (ModuleCat.{u} R) ⥤ CochainComplex (TopModuleCat.{u} R) ℕ :=
  fieldEtaleStalkTopRep K R ⋙ continuousCoefficientCochains R

/-- Continuous cohomology of the geometric stalk, functorial in the sheaf. -/
def fieldEtaleContinuousCohomology (n : ℕ) : Sheaf J (ModuleCat.{u} R) ⥤ TopModuleCat.{u} R :=
  fieldEtaleContinuousCochains K R ⋙ HomologicalComplex.homologyFunctor _ (.up ℕ) n

end

end HodgeConjecture
