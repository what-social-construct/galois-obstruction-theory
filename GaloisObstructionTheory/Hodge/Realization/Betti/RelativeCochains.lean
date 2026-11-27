module

public import GaloisObstructionTheory.Hodge.Realization.Betti.SingularCochains
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

@[expose] public section

/-!
# Relative rational cochains and forgetting supports

Relative cochains are the kernel of restriction to a simplicial subcomplex.
For a map of pairs, pullback preserves this kernel. The inclusion into
absolute cochains gives a natural map in each cohomological degree.
Adapted from the Hodge project's relative cochains and their naturality.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.RelativeCochains

open CategoryTheory HomologicalComplex Opposite Simplicial

universe u

section Pair

variable {S : SSet.{u}} (B : S.Subcomplex)

/-- Original cochain restriction to the actual subcomplex. -/
def restriction : SimplicialCochains.complex S ⟶ SimplicialCochains.complex B.toSSet :=
  SimplicialCochains.pullback B.ι

def restrictionLinear (n : ℕ) :
    SimplicialCochains.Cochain S n →ₗ[ℚ] SimplicialCochains.Cochain B.toSSet n :=
  ((restriction B).f n).hom

@[simp]
theorem restrictionLinear_apply (n : ℕ) (φ : SimplicialCochains.Cochain S n)
    (σ : B.toSSet.obj (op ⦋n⦌)) : restrictionLinear B n φ σ = φ σ.val := rfl

/-- Original simplex functions vanishing on the actual subcomplex. -/
abbrev Cochain (n : ℕ) := LinearMap.ker (restrictionLinear B n)

theorem cochain_vanish (n : ℕ) (φ : Cochain B n) (σ : B.toSSet.obj (op ⦋n⦌)) :
    φ.val σ.val = 0 := congrFun φ.property σ

/-- Original restriction commutes with the original alternating differential. -/
theorem restriction_differential (n : ℕ) (φ : SimplicialCochains.Cochain S n) :
    restrictionLinear B (n + 1) (SimplicialCochains.differential S n φ) =
      SimplicialCochains.differential B.toSSet n (restrictionLinear B n φ) := by
  have h := congrArg (fun f ↦ f.hom φ) ((restriction B).comm n (n + 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, SimplicialCochains.complex_d] at h
  exact h.symm

/-- The actual alternating differential restricted to relative cochains. -/
def differential (n : ℕ) : Cochain B n →ₗ[ℚ] Cochain B (n + 1) where
  toFun φ := ⟨SimplicialCochains.differential S n φ.val, by
    rw [LinearMap.mem_ker, restriction_differential, φ.property, map_zero]⟩
  map_add' φ ψ := Subtype.ext (map_add _ _ _)
  map_smul' q φ := by
    apply Subtype.ext
    change SimplicialCochains.differential S n (q • φ.val) =
      q • SimplicialCochains.differential S n φ.val
    exact map_smul _ _ _

@[simp]
theorem differential_val (n : ℕ) (φ : Cochain B n) :
    (differential B n φ).val = SimplicialCochains.differential S n φ.val := rfl

theorem differential_squared (n : ℕ) :
    differential B (n + 1) ∘ₗ differential B n = 0 := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  exact SimplicialCochains.differential_squared S n φ.val

/-- The actual relative kernel-module cochain complex. -/
def complex : CochainComplex (ModuleCat.{u} ℚ) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of ℚ (Cochain B n))
    (fun n ↦ ModuleCat.ofHom (differential B n))
    (fun n ↦ ModuleCat.hom_ext (differential_squared B n))

@[simp]
theorem complex_d (n : ℕ) : (complex B).d n (n + 1) = ModuleCat.ofHom (differential B n) :=
  CochainComplex.of_d (fun n ↦ ModuleCat.of ℚ (Cochain B n))
    (fun n ↦ ModuleCat.ofHom (differential B n)) n

/-- The original inclusion of vanishing cochains in all simplex functions. -/
def inclusion : complex B ⟶ SimplicialCochains.complex S where
  f n := ModuleCat.ofHom (LinearMap.ker (restrictionLinear B n)).subtype
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [complex_d, SimplicialCochains.complex_d]
    rfl

@[simp]
theorem inclusion_apply (n : ℕ) (φ : Cochain B n) : (inclusion B).f n φ = φ.val := rfl

abbrev Cohomology (n : ℕ) := (complex B).homology n

/-- Forget relative support, using the original inclusion of actual cochains. -/
def forget (n : ℕ) : Cohomology B n ⟶ (SimplicialCochains.complex S).homology n :=
  homologyMap (inclusion B) n

end Pair

section PairMaps

variable {S T : SSet.{u}} {A : S.Subcomplex} {B : T.Subcomplex}

/-- Original pullback under a genuine map of simplicial pairs. -/
def pullbackLinear (f : S ⟶ T) (h : A ≤ B.preimage f) (n : ℕ) :
    Cochain B n →ₗ[ℚ] Cochain A n where
  toFun φ := ⟨(SimplicialCochains.pullback f).f n φ.val, by
    funext σ
    exact cochain_vanish B n φ ⟨f.app (op ⦋n⦌) σ.val, h _ σ.property⟩⟩
  map_add' φ ψ := Subtype.ext (map_add _ _ _)
  map_smul' q φ := by
    apply Subtype.ext
    funext σ
    rfl

def pullback (f : S ⟶ T) (h : A ≤ B.preimage f) : complex B ⟶ complex A where
  f n := ModuleCat.ofHom (pullbackLinear f h n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [complex_d, complex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    have he := congrArg (fun g ↦ g.hom φ.val)
      ((SimplicialCochains.pullback f).comm i (i + 1))
    rw [SimplicialCochains.complex_d, SimplicialCochains.complex_d] at he
    change SimplicialCochains.differential S i ((SimplicialCochains.pullback f).f i φ.val) =
      (SimplicialCochains.pullback f).f (i + 1) (SimplicialCochains.differential T i φ.val) at he
    exact he

@[reassoc]
theorem pullback_inclusion (f : S ⟶ T) (h : A ≤ B.preimage f) :
    pullback f h ≫ inclusion A = inclusion B ≫ SimplicialCochains.pullback f := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

end PairMaps

section Simplicial

variable {S T U : SSet.{u}} {A : S.Subcomplex} {B : T.Subcomplex} {C : U.Subcomplex}

/-- Actual pair conditions compose by applying the two original simplex maps. -/
theorem pairCondition_comp {f : S ⟶ T} {g : T ⟶ U}
    (hf : A ≤ B.preimage f) (hg : B ≤ C.preimage g) :
    A ≤ C.preimage (f ≫ g) := by
  intro n σ hσ
  exact hg _ (hf _ hσ)

@[simp]
theorem pullbackLinear_apply (f : S ⟶ T) (h : A ≤ B.preimage f) (n : ℕ)
    (φ : Cochain B n) (σ : S.obj (op ⦋n⦌)) :
    (pullbackLinear f h n φ).val σ = φ.val (f.app (op ⦋n⦌) σ) := rfl

/-- The identity acts identically on the original vanishing-cochain complex. -/
@[simp]
theorem pullback_id (A : S.Subcomplex) (h : A ≤ A.preimage (𝟙 S)) :
    pullback (𝟙 S) h = 𝟙 (complex A) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  rfl

/-- Original relative precomposition is contravariantly functorial. -/
theorem pullback_comp (f : S ⟶ T) (g : T ⟶ U)
    (hf : A ≤ B.preimage f) (hg : B ≤ C.preimage g) :
    pullback (f ≫ g) (pairCondition_comp hf hg) = pullback g hg ≫ pullback f hf := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  rfl

/-- Equal actual simplex maps have equal pullbacks, independently of their pair proofs. -/
theorem pullback_congr {f g : S ⟶ T} (hfg : f = g)
    (hf : A ≤ B.preimage f) (hg : A ≤ B.preimage g) : pullback f hf = pullback g hg := by
  cases hfg
  rfl

/-- Native relative cohomology pullback induced by the original cochain map. -/
def cohomologyPullback (f : S ⟶ T) (h : A ≤ B.preimage f) (n : ℕ) :
    Cohomology B n ⟶ Cohomology A n := homologyMap (pullback f h) n

@[simp]
theorem cohomologyPullback_id (A : S.Subcomplex) (h : A ≤ A.preimage (𝟙 S)) (n : ℕ) :
    cohomologyPullback (𝟙 S) h n = 𝟙 (Cohomology A n) := by
  simp only [cohomologyPullback, pullback_id, homologyMap_id]

theorem cohomologyPullback_comp (f : S ⟶ T) (g : T ⟶ U)
    (hf : A ≤ B.preimage f) (hg : B ≤ C.preimage g) (n : ℕ) :
    cohomologyPullback (f ≫ g) (pairCondition_comp hf hg) n =
      cohomologyPullback g hg n ≫ cohomologyPullback f hf n := by
  simp only [cohomologyPullback, pullback_comp f g hf hg, homologyMap_comp]

theorem cohomologyPullback_congr {f g : S ⟶ T} (hfg : f = g)
    (hf : A ≤ B.preimage f) (hg : A ≤ B.preimage g) (n : ℕ) :
    cohomologyPullback f hf n = cohomologyPullback g hg n := by
  cases hfg
  rfl

/-- Forgetting support commutes with the native cohomology map of the same original pair map. -/
@[reassoc]
theorem cohomologyPullback_forget (f : S ⟶ T) (h : A ≤ B.preimage f) (n : ℕ) :
    cohomologyPullback f h n ≫ forget A n =
      forget B n ≫ homologyMap (SimplicialCochains.pullback f) n := by
  simp only [cohomologyPullback, forget]
  rw [← homologyMap_comp, ← homologyMap_comp, pullback_inclusion]

end Simplicial

end HodgeConjecture.RelativeCochains

namespace HodgeConjecture.SingularSubcomplexes

open CategoryTheory Opposite Simplicial

universe u

/-- The continuous simplex underlying a singular simplex. -/
def simplexMap (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj X).obj n) : SimplexCategory.toTop.{u}.obj n.unop ⟶ X := σ.down

/-- Singular simplices contained in the specified subset. -/
def subsetSingular (X : TopCat.{u}) (U : Set X) : (TopCat.toSSet.obj X).Subcomplex where
  obj n := {σ | ∀ t, simplexMap X n σ t ∈ U}
  map f _σ hσ t := hσ ((SimplexCategory.toTop.{u}.map f.unop) t)

end HodgeConjecture.SingularSubcomplexes

namespace HodgeConjecture.RelativeCochains

open CategoryTheory SingularSubcomplexes

universe u

theorem subsetCondition {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Set X) (V : Set Y)
    (h : Set.MapsTo f U V) :
    subsetSingular X U ≤ (subsetSingular Y V).preimage (TopCat.toSSet.map f) := by
  intro n σ hσ t
  exact h (hσ t)

/-- For a continuous map of pairs, relative pullback commutes with forgetting
support to the rational singular cohomology of the ambient space. -/
theorem singularPullback_forget {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Set X) (V : Set Y)
    (h : Set.MapsTo f U V) (n : ℕ) :
    cohomologyPullback (TopCat.toSSet.map f) (subsetCondition f U V h) n ≫
        forget (subsetSingular X U) n =
      forget (subsetSingular Y V) n ≫ SingularCochains.cohomologyPullback f n :=
  cohomologyPullback_forget (TopCat.toSSet.map f) (subsetCondition f U V h) n

end HodgeConjecture.RelativeCochains

end
