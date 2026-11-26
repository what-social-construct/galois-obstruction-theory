module

public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionPushforwardStalk
public import GaloisObstructionTheory.Jacobian.General.Galois.CanonicalNormalClosure
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

public section

/-!
# Epimorphisms under the finite collision pushforward

A geometric point over the base field detects epimorphisms of abelian
sheaves. On a split chart the pushforward stalk map is the finite product
of the maps on the lifted stalks.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CollisionIdeals

universe u

noncomputable section

private theorem epi_of_fieldStalk_map_epi {K Ω : Type u} [Field K] [Field Ω] [IsSepClosed Ω]
    (q : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K))
    {F G : Sheaf (Scheme.smallEtaleTopology (Spec (CommRingCat.of K))) AddCommGrpCat.{u}}
    (f : F ⟶ G) (h : Epi ((Scheme.pointSmallEtale q).sheafFiber.map f)) : Epi f := by
  let s : ∀ _ : Unit, Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K) := fun _ ↦ q
  have hs : (⋃ i, Set.range (s i)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨(), default, Subsingleton.elim _ _⟩
  let c := Scheme.isConservative_pointSmallEtale (Ω := fun _ : Unit ↦ Ω) s hs
  let : ∀ φ : (ObjectProperty.ofObj (fun i ↦ Scheme.pointSmallEtale (s i))).FullSubcategory,
      Epi (φ.obj.sheafFiber.map f) := by
    rintro ⟨_, ⟨i⟩⟩
    exact h
  exact (c.jointlyReflectEpimorphisms AddCommGrpCat.{u}).epi f

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

local notation "p" => affineCollisionMap K (CollisionAlgebra K L)

/-- The pushforward of abelian sheaves along the affine collision spectrum
preserves epimorphisms, as seen on a supplied normal-closure chart. -/
theorem collisionPushforward_preservesEpimorphisms_of_normalClosure
    (N Ω : Type u) [Field N] [Field Ω] [IsSepClosed Ω]
    [Algebra K N] [Algebra K Ω] [Algebra N Ω] [IsScalarTower K N Ω]
    [FiniteDimensional K N] [Algebra.IsSeparable K N] [IsNormalClosure K L N] :
    (Scheme.etalePushforward (p) AddCommGrpCat.{u}).PreservesEpimorphisms where
  preserves {F G} f _ := by
    let q := affineCollisionMap K Ω
    let Φ := Scheme.pointSmallEtale q
    apply epi_of_fieldStalk_map_epi q
    let U := Scheme.Etale.mk (p)
    let w₀ := collisionSplitChartPoint K N Ω
    let s := collisionEtaleSplitChart K L N Ω
    let hs := collisionEtaleSplitChart_point K L N Ω
    let hcover := collisionEtaleSplitChartGraph_cover K L N Ω
    let hdisjoint := collisionEtaleSplitChartGraph_disjoint K L N Ω
    let (x : Φ.fiber.obj U) : IsOpenImmersion (prod.lift (s x) (𝟙 _)).left :=
      collisionEtaleSplitChartGraph_isOpenImmersion K L N Ω x
    let e := etalePushforwardStalkIsoOfSplit (p) Φ w₀ (A := AddCommGrpCat.{u}) s hs hcover hdisjoint
    let loc := (Scheme.etaleLocalizationSheafEquiv (p) AddCommGrpCat.{u}).functor
    let a (x : Φ.fiber.obj U) := (Φ.over x).sheafFiber.map (loc.map f)
    let (x : Φ.fiber.obj U) : Epi (a x) := by
      dsimp only [a]
      infer_instance
    let b := Φ.sheafFiber.map ((Scheme.etalePushforward (p) AddCommGrpCat.{u}).map f)
    have h : b ≫ (e G).hom = (e F).hom ≫ Limits.Pi.map a :=
      etalePushforwardStalkIsoOfSplit_naturality (p) Φ w₀ (A := AddCommGrpCat.{u}) s hs hcover hdisjoint f
    change Epi b
    apply (epi_comp_iff_of_isIso b (e G).hom).mp
    rw [h]
    infer_instance

/-- The affine collision pushforward preserves epimorphisms for every
finite separable extension. -/
theorem collisionPushforward_preservesEpimorphisms :
    (Scheme.etalePushforward (p) AddCommGrpCat.{u}).PreservesEpimorphisms := by
  let D := canonicalNormalClosureData K L
  let : IsNormalClosure K L (CanonicalNormalClosure K L) := D.normalClosure
  let : FiniteDimensional K (CanonicalNormalClosure K L) := D.finiteNormal
  let : Algebra.IsSeparable K (CanonicalNormalClosure K L) := canonicalNormalClosure_isSeparable K L
  exact collisionPushforward_preservesEpimorphisms_of_normalClosure K L
    (CanonicalNormalClosure K L) (AlgebraicClosure K)

end

end HodgeConjecture
