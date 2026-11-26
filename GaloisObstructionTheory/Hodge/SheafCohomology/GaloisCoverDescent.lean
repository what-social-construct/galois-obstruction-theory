module

public import GaloisObstructionTheory.Hodge.SheafCohomology.GaloisCoverGraphs
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.CategoryTheory.Adjunction.Limits

@[expose] public section

/-!
# Descent along a Galois cover

When the graphs of the endomorphisms of a cover of the terminal object
cover its self-product, the sheaf condition identifies global sections
with the sections fixed under those endomorphisms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w t

section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Type w} [Ring R] {W : C} {ι : Type t}
  (F : Sheaf J (ModuleCat.{w} R)) (g : ι → (W ⟶ W))

/-- The fixed submodule of sections under pullback by the specified endomorphisms. -/
def coverInvariantSections : Submodule R (F.obj.obj (op W)) where
  carrier := {x | ∀ i, F.obj.map (g i).op x = x}
  zero_mem' := fun i ↦ map_zero (F.obj.map (g i).op).hom
  add_mem' := fun hx hy i ↦ by
    change (F.obj.map (g i).op).hom _ = _
    rw [map_add, hx i, hy i]
  smul_mem' := fun r _ hx i ↦ by
    change (F.obj.map (g i).op).hom _ = _
    rw [map_smul, hx i]

@[simp]
theorem mem_coverInvariantSections (x : F.obj.obj (op W)) :
    x ∈ coverInvariantSections F g ↔ ∀ i, F.obj.map (g i).op x = x := Iff.rfl

variable {F}

/-- A sheaf morphism takes fixed sections to fixed sections. -/
def coverInvariantSectionsMap {G : Sheaf J (ModuleCat.{w} R)} (α : F ⟶ G) :
    coverInvariantSections F g →ₗ[R] coverInvariantSections G g :=
  ((α.hom.app (op W)).hom.comp (coverInvariantSections F g).subtype).codRestrict _ (by
    intro x i
    change G.obj.map (g i).op (α.hom.app (op W) x.val) = α.hom.app (op W) x.val
    rw [← ConcreteCategory.comp_apply, ← α.hom.naturality, ConcreteCategory.comp_apply,
      x.property i])

@[simp]
theorem coverInvariantSectionsMap_apply {G : Sheaf J (ModuleCat.{w} R)} (α : F ⟶ G)
    (x : coverInvariantSections F g) :
    (coverInvariantSectionsMap g α x).val = α.hom.app (op W) x.val := rfl

variable (F) {T : C} (hT : IsTerminal T)

/-- Restriction from the terminal object takes values in the fixed submodule. -/
def restrictToCoverInvariants :
    F.obj.obj (op T) →ₗ[R] coverInvariantSections F g :=
  (F.obj.map (hT.from W).op).hom.codRestrict _ (by
    intro x i
    change F.obj.map (g i).op (F.obj.map (hT.from W).op x) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      hT.hom_ext (g i ≫ hT.from W) (hT.from W)])

variable [HasBinaryProducts C]
  (hcover : Sieve.generate (.singleton (hT.from W)) ∈ J T)
  (hgraphs : Sieve.ofArrows (fun _ : ι ↦ W) (fun i ↦ prod.lift (g i) (𝟙 W)) ∈ J (W ⨯ W))

/-- Restriction to a cover of the terminal object identifies global sections
with fixed sections when the endomorphism graphs cover the self-product. -/
noncomputable def coverRestrictionEquivInvariantSections :
    F.obj.obj (op T) ≃ₗ[R] coverInvariantSections F g := by
  let P := F.obj ⋙ forget (ModuleCat.{w} R)
  have hP : Presieve.IsSheaf J P :=
    (isSheaf_iff_isSheaf_of_type J P).mp
      (Presheaf.isSheaf_comp_of_isSheaf J F.obj (forget (ModuleCat.{w} R)) F.property)
  have hsingle := hP.isSheafFor (.singleton (hT.from W)) hcover
  have hinj := Presieve.isSeparatedFor_singleton.mp hsingle.isSeparatedFor
  refine LinearEquiv.ofBijective (restrictToCoverInvariants F g hT) ⟨?_, ?_⟩
  · intro x y hxy
    exact hinj (congrArg Subtype.val hxy)
  · intro x
    have hsep := (hP.isSheafFor (Presieve.ofArrows (fun _ : ι ↦ W)
      (fun i ↦ prod.lift (g i) (𝟙 W))) hgraphs).isSeparatedFor
    have hfst_snd : P.map (prod.fst : W ⨯ W ⟶ W).op x.val =
        P.map (prod.snd : W ⨯ W ⟶ W).op x.val := by
      apply hsep.ext
      rintro _ _ ⟨i⟩
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp, ← op_comp, ← op_comp, prod.lift_fst, prod.lift_snd, op_id, P.map_id]
      exact x.property i
    obtain ⟨y, hy, _⟩ := Presieve.isSheafFor_singleton.mp hsingle x.val (by
      intro Z p q _
      have h := congrArg (fun z ↦ P.map (prod.lift p q).op z) hfst_snd
      simpa only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        prod.lift_fst, prod.lift_snd] using h)
    exact ⟨y, Subtype.ext hy⟩

/-- The descent equivalence is given by restriction on underlying sections. -/
@[simp]
theorem coverRestrictionEquivInvariantSections_apply (x : F.obj.obj (op T)) :
    (coverRestrictionEquivInvariantSections F g hT hcover hgraphs x).val =
      F.obj.map (hT.from W).op x := by
  unfold coverRestrictionEquivInvariantSections restrictToCoverInvariants
  rfl

/-- Descent to fixed sections commutes with morphisms of sheaves. -/
theorem coverRestrictionEquivInvariantSections_naturality
    {G : Sheaf J (ModuleCat.{w} R)} (α : F ⟶ G) (x : F.obj.obj (op T)) :
    coverInvariantSectionsMap g α (coverRestrictionEquivInvariantSections F g hT hcover hgraphs x) =
      coverRestrictionEquivInvariantSections G g hT hcover hgraphs (α.hom.app (op T) x) := by
  apply Subtype.ext
  simp only [coverInvariantSectionsMap_apply, coverRestrictionEquivInvariantSections_apply]
  exact ConcreteCategory.congr_hom (α.hom.naturality (hT.from W).op) x

end Site

section FiniteGalois

open AlgebraicGeometry

noncomputable section

variable (K N R : Type u) [Field K] [Field N] [Algebra K N]
  [FiniteDimensional K N] [IsGalois K N] [Ring R]

local notation "S" => Spec (CommRingCat.of K)
local notation "W" => splittingFieldEtaleObject K N
local notation "T" => Scheme.Etale.mk (𝟙 S)
local notation "J" => Scheme.smallEtaleTopology (Spec (CommRingCat.of K))
local notation "hT" => MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale) S

/-- The spectrum of a finite Galois extension covers the terminal object
in the small étale site of the base field. -/
theorem finiteGaloisCover_coversTerminal :
    Sieve.generate (.singleton ((hT).from W)) ∈ J T := by
  have h : Sieve.ofArrows (fun _ : PUnit.{1} ↦ W) (fun _ ↦ (hT).from W) ∈ J T := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    let : Nonempty (W).left := (inferInstance : Nonempty (PrimeSpectrum N))
    let : Subsingleton (T).left := (inferInstance : Subsingleton (PrimeSpectrum K))
    exact ⟨PUnit.unit, Classical.choice ‹Nonempty (W).left›, Subsingleton.elim _ _⟩
  simpa only [Sieve.ofArrows, Presieve.ofArrows_pUnit] using h

/-- The automorphism graphs cover the self-product in the small étale site. -/
theorem finiteGaloisCover_graphsCover :
    Sieve.ofArrows (fun _ : N ≃ₐ[K] N ↦ W)
      (fun σ ↦ prod.lift (galoisCoverAutomorphism K N σ) (𝟙 W)) ∈ J (W ⨯ W) :=
  (Scheme.ofArrows_mem_smallEtaleTopology_iff (galoisCoverGraph K N)).mpr
    (galoisCoverGraph_cover K N)

variable (F : Sheaf (Scheme.smallEtaleTopology (Spec (CommRingCat.of K))) (ModuleCat.{u} R))

/-- Global sections over a field identify with the fixed sections over
a finite Galois extension. The map is restriction to that extension. -/
def finiteGaloisCoverRestrictionEquiv :
    F.obj.obj (op T) ≃ₗ[R] coverInvariantSections F (galoisCoverAutomorphism K N) := by
  exact coverRestrictionEquivInvariantSections F _ (hT) (finiteGaloisCover_coversTerminal K N)
    (finiteGaloisCover_graphsCover K N)

@[simp]
theorem finiteGaloisCoverRestrictionEquiv_apply (x : F.obj.obj (op T)) :
    (finiteGaloisCoverRestrictionEquiv K N R F x).val = F.obj.map ((hT).from W).op x :=
  coverRestrictionEquivInvariantSections_apply F _ hT _ _ x

theorem finiteGaloisCoverRestrictionEquiv_naturality
    {G : Sheaf J (ModuleCat.{u} R)} (α : F ⟶ G) (x : F.obj.obj (op T)) :
    coverInvariantSectionsMap (galoisCoverAutomorphism K N) α
        (finiteGaloisCoverRestrictionEquiv K N R F x) =
      finiteGaloisCoverRestrictionEquiv K N R G (α.hom.app (op T) x) :=
  coverRestrictionEquivInvariantSections_naturality F _ hT _ _ α x

end

end FiniteGalois

end HodgeConjecture
