module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleStalkAction
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

public section

/-!
# The geometric skyscraper unit over a field

The geometric stalk detects monomorphisms on the small étale site of a
field. The stalk of the unit into the geometric skyscraper has a left
inverse by adjunction, so the unit is monic and splits on injective sheaves.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

variable (K Ω R : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [CommRing R]

local notation "S" => Spec (CommRingCat.of K)
local notation "J" => Scheme.smallEtaleTopology (S)
local notation "q" => affineCollisionMap K Ω
local notation "Φ" => Scheme.pointSmallEtale (q)
local notation "Fiber" => GrothendieckTopology.Point.sheafFiber (A := ModuleCat R) (Φ)

local instance : HasProducts.{u} (ModuleCat.{u} R) := fun I ↦
  (ModuleCat.hasLimits (R := R)).has_limits_of_shape (Discrete I)

/-- The geometric stalk over a field is left adjoint to its skyscraper functor. -/
abbrev fieldEtaleSkyscraperAdjunction :
    (Φ).sheafFiber (A := ModuleCat.{u} R) ⊣ (Φ).skyscraperSheafFunctor (A := ModuleCat.{u} R) :=
  (Φ).skyscraperSheafAdjunction

local notation "adj" => fieldEtaleSkyscraperAdjunction K Ω R

/-- The geometric point over a field detects monomorphisms of module sheaves. -/
theorem fieldEtaleStalk_mono_of_map_mono {F G : Sheaf J (ModuleCat.{u} R)}
    (f : F ⟶ G) (h : Mono ((Fiber).map f)) : Mono f := by
  let s : ∀ _ : Unit, Spec (CommRingCat.of Ω) ⟶ S := fun _ ↦ q
  have hs : (⋃ i, Set.range (s i)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨(), default, Subsingleton.elim _ _⟩
  let c := Scheme.isConservative_pointSmallEtale (Ω := fun _ : Unit ↦ Ω) s hs
  let : ∀ φ : (ObjectProperty.ofObj (fun i ↦ Scheme.pointSmallEtale (s i))).FullSubcategory,
      Mono (φ.obj.sheafFiber.map f) := by
    rintro ⟨_, ⟨i⟩⟩
    exact h
  let : (J).HasSheafCompose (forget (ModuleCat.{u} R)) :=
    hasSheafCompose_of_preservesLimitsOfSize (J) (F := forget (ModuleCat.{u} R))
  exact (c.jointlyReflectMonomorphisms (ModuleCat.{u} R)).mono f

/-- Every module sheaf over a field embeds in the geometric skyscraper of its stalk. -/
instance fieldEtaleSkyscraperUnit_mono (F : Sheaf J (ModuleCat.{u} R)) :
    Mono ((adj).unit.app F) :=
  fieldEtaleStalk_mono_of_map_mono K Ω R _ (mono_of_mono_fac ((adj).left_triangle_components F))

/-- An injective sheaf is a retract of the geometric skyscraper of its stalk. -/
def fieldEtaleSkyscraperUnit_splitMono (F : Sheaf J (ModuleCat.{u} R)) [Injective F] :
    SplitMono ((adj).unit.app F) := by
  let η : F ⟶ _ := (adj).unit.app F
  let : Mono η := fieldEtaleSkyscraperUnit_mono K Ω R F
  change SplitMono η
  exact ⟨Injective.factorThru (𝟙 F) η, Injective.comp_factorThru (𝟙 F) η⟩

end

end HodgeConjecture
