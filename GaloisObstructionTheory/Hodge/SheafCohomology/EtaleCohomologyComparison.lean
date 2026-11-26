module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleSheafComparison
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleLocalization
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

@[expose] public section

/-!
# Cohomology of small étale sheaves

In degree zero, the cohomology of an abelian sheaf on the small étale site
identifies naturally with its sections on the identity test scheme. For a
module sheaf we take cohomology of its underlying abelian sheaf. The
clopen sheaf splitting gives a biproduct splitting in each degree.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (S : Scheme.{u})

/-- The identity test scheme is terminal on the small étale site. -/
def etaleIdentityIsTerminal : IsTerminal (Scheme.Etale.mk (𝟙 S)) :=
  MorphismProperty.Over.mkIdTerminal @AlgebraicGeometry.Etale S

section Pushforward

variable {X S} (p : X ⟶ S) [AlgebraicGeometry.Etale p]

/-- The identity on `X` and the pullback of the identity on `S` are terminal
objects of the small étale site of `X`. -/
def etalePushforwardTerminalIso :
    Scheme.Etale.mk (𝟙 X) ≅
      (Scheme.etaleLocalization p).inverse.obj
        ((Over.star (Scheme.Etale.mk p)).obj (Scheme.Etale.mk (𝟙 S))) :=
  (etaleIdentityIsTerminal X).uniqueUpToIso
    (((etaleIdentityIsTerminal S).isTerminalObj (Over.star (Scheme.Etale.mk p))).isTerminalObj
      (Scheme.etaleLocalization p).inverse)

variable {A : Type*} [Category* A]

/-- Global sections of an étale pushforward are global sections on its source. -/
def etalePushforwardGlobalSectionsIso (F : Sheaf X.smallEtaleTopology A) :
    ((Scheme.etalePushforward p A).obj F).obj.obj (op (Scheme.Etale.mk (𝟙 S))) ≅
      F.obj.obj (op (Scheme.Etale.mk (𝟙 X))) :=
  F.obj.mapIso (etalePushforwardTerminalIso p).op

theorem etalePushforwardGlobalSectionsIso_naturality
    {F G : Sheaf X.smallEtaleTopology A} (a : F ⟶ G) :
    ((Scheme.etalePushforward p A).map a).hom.app (op (Scheme.Etale.mk (𝟙 S))) ≫
        (etalePushforwardGlobalSectionsIso p G).hom =
      (etalePushforwardGlobalSectionsIso p F).hom ≫
        a.hom.app (op (Scheme.Etale.mk (𝟙 X))) :=
  (a.hom.naturality (etalePushforwardTerminalIso p).hom.op).symm

end Pushforward

/-- Cohomology in the universe of the coefficients on the small étale site. -/
abbrev etaleCohomologyFunctor (n : ℕ) :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  Sheaf.functorH S.smallEtaleTopology n

/-- Degree-zero étale cohomology gives sections on the identity test scheme. -/
def etaleH0SectionsEquiv (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleCohomologyFunctor S 0).obj F ≃+ F.obj.obj (op (Scheme.Etale.mk (𝟙 S))) :=
  Sheaf.H.equiv₀ F (etaleIdentityIsTerminal S)

theorem etaleH0SectionsEquiv_naturality
    {F G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}} (a : F ⟶ G)
    (z : (etaleCohomologyFunctor S 0).obj F) :
    etaleH0SectionsEquiv S G ((etaleCohomologyFunctor S 0).map a z) =
      a.hom.app (op (Scheme.Etale.mk (𝟙 S))) (etaleH0SectionsEquiv S F z) :=
  (Sheaf.H.equiv₀_naturality (etaleIdentityIsTerminal S) a z).symm

variable (R : Type u) [CommRing R]

-- Restriction of scalars along `ℤ → R` has a left adjoint, so the forgetful
-- functor preserves even the larger limits involved in the small étale site.
instance etaleModuleHasSheafCompose :
    S.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) := by
  let G := ModuleCat.restrictScalars.{u} (Int.castRingHom R) ⋙
    forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}
  let : G.IsRightAdjoint := by dsimp [G]; infer_instance
  change S.smallEtaleTopology.HasSheafCompose G
  exact hasSheafCompose_of_preservesLimitsOfSize (J := S.smallEtaleTopology) (F := G)

instance etaleModuleSheafCompose_additive :
    (sheafCompose S.smallEtaleTopology (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).Additive where
  map_add := by
    intro F G a b
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext W
    change (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map (a.hom.app W + b.hom.app W) = _
    exact Functor.map_add _

/-- Cohomology of the underlying abelian sheaf of a small étale module sheaf. -/
abbrev etaleModuleCohomologyFunctor (n : ℕ) :
    Sheaf S.smallEtaleTopology (ModuleCat.{u} R) ⥤ AddCommGrpCat.{u} :=
  sheafCompose S.smallEtaleTopology (forget₂ _ AddCommGrpCat.{u}) ⋙ etaleCohomologyFunctor S n

/-- In degree zero, the underlying abelian cohomology of a module sheaf
identifies with the additive group of its global sections. -/
def etaleH0ModuleSectionsEquiv (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} R)) :
    (etaleModuleCohomologyFunctor S R 0).obj F ≃+ F.obj.obj (op (Scheme.Etale.mk (𝟙 S))) :=
  etaleH0SectionsEquiv S
    ((sheafCompose S.smallEtaleTopology (forget₂ _ AddCommGrpCat.{u})).obj F)

theorem etaleH0ModuleSectionsEquiv_naturality
    {F G : Sheaf S.smallEtaleTopology (ModuleCat.{u} R)} (a : F ⟶ G)
    (z : (etaleModuleCohomologyFunctor S R 0).obj F) :
    etaleH0ModuleSectionsEquiv S R G ((etaleModuleCohomologyFunctor S R 0).map a z) =
      a.hom.app (op (Scheme.Etale.mk (𝟙 S))) (etaleH0ModuleSectionsEquiv S R F z) :=
  etaleH0SectionsEquiv_naturality S
    ((sheafCompose S.smallEtaleTopology (forget₂ _ AddCommGrpCat.{u})).map a) z

namespace CollisionSchemeDecomposition

variable {X Y : Scheme.{u}} {f : X ⟶ Y} (D : CollisionSchemeDecomposition f)
  {R : Type u} [CommRing R]
  (F : Sheaf (Scheme.smallEtaleTopology (collisionSpace f)) (ModuleCat.{u} R)) (n : ℕ)

local notation "H" => etaleModuleCohomologyFunctor (collisionSpace f) R n

local instance : PreservesBinaryBiproducts (H) :=
  preservesBinaryBiproducts_of_preservesBiproducts (H)

/-- Étale cohomology on the collision site splits into the cohomology of the
two localized restrictions pushed forward to the collision site. -/
def etaleCohomologySumIso :
    (H).obj F ≅ (H).obj (pushforwardLocalizedRestriction F D.diagonalEtaleObject) ⊞
      (H).obj (pushforwardLocalizedRestriction F D.offDiagonalEtaleObject) :=
  (H).mapIso (D.etaleSheafSumIso F) ≪≫ (H).mapBiprod _ _

/-- In every degree the induced cohomological projector is identity on the
diagonal summand and zero on the residual summand. -/
theorem etaleCohomologyProjector_square :
    (H).map (D.etaleSheafProjector F) ≫ (D.etaleCohomologySumIso F n).hom =
      (D.etaleCohomologySumIso F n).hom ≫ biprod.map (𝟙 _) 0 := by
  let A := pushforwardLocalizedRestriction F D.diagonalEtaleObject
  let B := pushforwardLocalizedRestriction F D.offDiagonalEtaleObject
  let P : A ⊞ B ⟶ A ⊞ B := biprod.map (𝟙 A) (0 : B ⟶ B)
  have h₁ := congrArg (H).map (D.etaleSheafProjector_square F)
  simp only [Functor.map_comp] at h₁
  have h₂ : (H).map P ≫ ((H).mapBiprod A B).hom =
      ((H).mapBiprod A B).hom ≫ biprod.map (𝟙 _) 0 := by
    apply biprod.hom_ext
    · simp only [P, Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst,
        biprod.map_fst, Category.comp_id, ← (H).map_comp]
    · simp only [P, Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd,
        biprod.map_snd, comp_zero, ← (H).map_comp, Functor.map_zero]
  change (H).map (D.etaleSheafProjector F) ≫
      ((H).map (D.etaleSheafSumIso F).hom ≫ ((H).mapBiprod A B).hom) =
      ((H).map (D.etaleSheafSumIso F).hom ≫ ((H).mapBiprod A B).hom) ≫ biprod.map (𝟙 _) 0
  rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]

end CollisionSchemeDecomposition

end

end HodgeConjecture
