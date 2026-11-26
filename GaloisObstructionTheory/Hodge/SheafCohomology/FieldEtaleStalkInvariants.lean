module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleGermInjectivity
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleStalkRepresentation
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldGaloisNeighborhoods
public import GaloisObstructionTheory.Hodge.SheafCohomology.GaloisCoverGermAction
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.RepresentationTheory.Invariants

@[expose] public section

/-!
# Global sections and invariant geometric germs over a field

The global-section germ is fixed by the absolute Galois group. Every fixed
germ comes from a finite Galois chart and descends along that cover because
the chart germ map is injective.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CollisionIdeals Opposite

universe u

noncomputable section

variable (K R : Type u) [Field K] [CommRing R]

local notation "Ω" => AlgebraicClosure K
local notation "S" => Spec (CommRingCat.of K)
local notation "J" => Scheme.smallEtaleTopology (Spec (CommRingCat.of K))
local notation "T" => Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "hT" => MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale) (S)
local notation "q" => affineCollisionMap K (AlgebraicClosure K)
local notation "Φ" => Scheme.pointSmallEtale (affineCollisionMap K (AlgebraicClosure K))

/-- The geometric point on the identity test scheme of the field. -/
def fieldEtaleIdentityPoint : (Φ).fiber.obj (T) :=
  Over.homMk (q) (Category.comp_id (q))

theorem fieldEtaleIdentityPoint_unique (z : (Φ).fiber.obj (T)) :
    z = fieldEtaleIdentityPoint K := by
  apply Over.OverMorphism.ext
  have hz := Over.w z
  change z.left ≫ 𝟙 (S) = (q) at hz
  change z.left = (q)
  exact (Category.comp_id _).symm.trans hz

variable (F : Sheaf (Scheme.smallEtaleTopology (Spec (CommRingCat.of K))) (ModuleCat.{u} R))

/-- The germ of a global section as an invariant of the geometric stalk. -/
def fieldEtaleSectionsToStalkInvariants :
    F.obj.obj (op (T)) →ₗ[R] (fieldEtaleStalkRepresentation K R F).invariants :=
  ((Φ).toPresheafFiber (T) (fieldEtaleIdentityPoint K) F.obj).hom.codRestrict _ (by
    intro v
    apply (Representation.mem_invariants _ _).mpr
    intro σ
    let z := (affineEtalePointHom K (Ω) σ).hom.app (T) (fieldEtaleIdentityPoint K)
    let g := (Φ).toPresheafFiber (T) (fieldEtaleIdentityPoint K) F.obj
    have h := ConcreteCategory.congr_hom
      (affineEtaleStalkAction_germ K (Ω) (ModuleCat.{u} R) σ F (T) (fieldEtaleIdentityPoint K)) v
    change (((affineEtaleStalkAction K (Ω) (ModuleCat.{u} R)) σ).asHom.app F) (g v) =
      (Φ).toPresheafFiber (T) z F.obj v at h
    change fieldEtaleStalkRepresentation K R F σ (g v) = g v
    have hz := congrArg (fun t ↦ (Φ).toPresheafFiber (T) t F.obj v) (fieldEtaleIdentityPoint_unique K z)
    exact (fieldEtaleStalkRepresentation_apply K R F σ (g v)).trans (h.trans hz))

/-- Global sections identify with the fixed vectors in the actual étale stalk. -/
def fieldEtaleSectionsEquivStalkInvariants :
    F.obj.obj (op (T)) ≃ₗ[R] (fieldEtaleStalkRepresentation K R F).invariants := by
  refine LinearEquiv.ofBijective (fieldEtaleSectionsToStalkInvariants K R F) ⟨?_, ?_⟩
  · intro v v' hv
    let : Subsingleton (T).left := (inferInstance : Subsingleton (PrimeSpectrum K))
    apply etaleSections_germ_injective_of_subsingleton (q) (T) (fieldEtaleIdentityPoint K) F
    have h := congrArg Subtype.val hv
    change (Φ).toPresheafFiber (T) (fieldEtaleIdentityPoint K) F.obj v =
      (Φ).toPresheafFiber (T) (fieldEtaleIdentityPoint K) F.obj v' at h
    exact h
  · intro m
    obtain ⟨N, s, hs⟩ := toPresheafFiber_exists_finiteGaloisChart K F.obj m.val
    let W := splittingFieldEtaleObject K N
    let w := collisionSplitChartPoint K N (Ω)
    let : Subsingleton W.left := (inferInstance : Subsingleton (PrimeSpectrum N))
    have hfix : s ∈ coverInvariantSections F (galoisCoverAutomorphism K N) := by
      apply (mem_coverInvariantSections F _ s).mpr
      intro σ
      obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (Ω) σ
      apply etaleSections_germ_injective_of_subsingleton (q) W w F
      have he := ConcreteCategory.congr_hom
        (splittingFieldGermMap_galoisCoverAutomorphism K N (Ω) F τ) s
      change (Φ).toPresheafFiber W w F.obj
          (F.obj.map (galoisCoverAutomorphism K N (AlgEquiv.restrictNormalHom N τ)).op s) =
        ((affineEtaleStalkAction K (Ω) (ModuleCat.{u} R)) τ).asHom.app F
          ((Φ).toPresheafFiber W w F.obj s) at he
      change (Φ).toPresheafFiber W w F.obj s = m.val at hs
      rw [hτ, hs] at he
      have hm := (Representation.mem_invariants _ _).mp m.property τ
      rw [fieldEtaleStalkRepresentation_apply] at hm
      exact he.trans (hm.trans hs.symm)
    let e := finiteGaloisCoverRestrictionEquiv K N R F
    let t := e.symm ⟨s, hfix⟩
    have ht : F.obj.map ((hT).from W).op t = s := by
      have h := congrArg Subtype.val (e.apply_symm_apply ⟨s, hfix⟩)
      change (finiteGaloisCoverRestrictionEquiv K N R F t).val = s at h
      simpa only [finiteGaloisCoverRestrictionEquiv_apply] using h
    refine ⟨t, Subtype.ext ?_⟩
    change (Φ).toPresheafFiber (T) (fieldEtaleIdentityPoint K) F.obj t = m.val
    have h := (Φ).toPresheafFiber_w_apply ((hT).from W) w F.obj t
    rw [ht] at h
    have hz := congrArg (fun z ↦ (Φ).toPresheafFiber (T) z F.obj t)
      (fieldEtaleIdentityPoint_unique K ((Φ).fiber.map ((hT).from W) w))
    exact hz.symm.trans (h.symm.trans hs)

/-- The comparison sends a global section to its germ at the canonical point. -/
@[simp]
theorem fieldEtaleSectionsEquivStalkInvariants_apply (v : F.obj.obj (op (T))) :
    (fieldEtaleSectionsEquivStalkInvariants K R F v).val =
      (Φ).toPresheafFiber (T) (fieldEtaleIdentityPoint K) F.obj v := by
  unfold fieldEtaleSectionsEquivStalkInvariants fieldEtaleSectionsToStalkInvariants
  rfl

variable {F}

/-- A sheaf morphism induces the linear map on fixed stalk germs. -/
def fieldEtaleStalkInvariantsMap {F' : Sheaf J (ModuleCat.{u} R)} (a : F ⟶ F') :
    (fieldEtaleStalkRepresentation K R F).invariants →ₗ[R]
      (fieldEtaleStalkRepresentation K R F').invariants :=
  (((Φ).sheafFiber.map a).hom.comp (fieldEtaleStalkRepresentation K R F).invariants.subtype).codRestrict
    _ (by
      intro m
      apply (Representation.mem_invariants _ _).mpr
      intro σ
      change fieldEtaleStalkRepresentation K R F' σ ((Φ).sheafFiber.map a m.val) =
        (Φ).sheafFiber.map a m.val
      rw [← fieldEtaleStalkRepresentation_naturality K R a,
        (Representation.mem_invariants _ _).mp m.property σ])

@[simp]
theorem fieldEtaleStalkInvariantsMap_apply {F' : Sheaf J (ModuleCat.{u} R)} (a : F ⟶ F')
    (m : (fieldEtaleStalkRepresentation K R F).invariants) :
    (fieldEtaleStalkInvariantsMap K R a m).val = (Φ).sheafFiber.map a m.val := rfl

/-- Taking the invariant germ of a global section is natural in the sheaf. -/
theorem fieldEtaleSectionsEquivStalkInvariants_naturality
    {F' : Sheaf J (ModuleCat.{u} R)} (a : F ⟶ F') (v : F.obj.obj (op (T))) :
    fieldEtaleStalkInvariantsMap K R a (fieldEtaleSectionsEquivStalkInvariants K R F v) =
      fieldEtaleSectionsEquivStalkInvariants K R F' (a.hom.app (op (T)) v) := by
  apply Subtype.ext
  simp only [fieldEtaleStalkInvariantsMap_apply, fieldEtaleSectionsEquivStalkInvariants_apply]
  exact (Φ).toPresheafFiber_naturality_apply a.hom (T) (fieldEtaleIdentityPoint K) v

end

end HodgeConjecture
