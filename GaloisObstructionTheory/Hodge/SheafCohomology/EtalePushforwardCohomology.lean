module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleCohomologyComparison
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtalePullbackAdjunction
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

@[expose] public section

/-!
# Cohomology of exact étale pushforward

The isomorphism on global sections identifies the étale pullback of a
constant sheaf with a constant sheaf. When pushforward is exact, the Ext
adjunction then compares cohomology in all degrees.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite

universe u

noncomputable section

variable {X S : Scheme.{u}} (p : X ⟶ S) [AlgebraicGeometry.Etale p]

/-- Global sections of étale pushforward, as an isomorphism of functors. -/
def etalePushforwardGlobalSectionsNatIso (A : Type*) [Category* A] :
    Scheme.etalePushforward p A ⋙
      (sheafSections S.smallEtaleTopology A).obj (op (Scheme.Etale.mk (𝟙 S))) ≅
    (sheafSections X.smallEtaleTopology A).obj (op (Scheme.Etale.mk (𝟙 X))) :=
  NatIso.ofComponents (etalePushforwardGlobalSectionsIso p)
    (fun a ↦ etalePushforwardGlobalSectionsIso_naturality p a)

local notation "P" => Scheme.etalePushforward p AddCommGrpCat
local notation "L" => Scheme.etalePullback p AddCommGrpCat

/-- The left adjoint to étale pushforward carries constant abelian sheaves
to constant abelian sheaves. -/
def etalePullbackConstantNatIso :
    constantSheaf S.smallEtaleTopology AddCommGrpCat.{u} ⋙ (L) ≅
      constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (((constantSheafAdj S.smallEtaleTopology AddCommGrpCat.{u} (etaleIdentityIsTerminal S)).comp
    (Scheme.etalePullbackPushforwardAdj p AddCommGrpCat.{u})).ofNatIsoRight
      (etalePushforwardGlobalSectionsNatIso p AddCommGrpCat.{u})).leftAdjointUniq
    (constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u} (etaleIdentityIsTerminal X))

variable [PreservesFiniteColimits (Scheme.etalePushforward p AddCommGrpCat.{u})]

/-- An exact étale pushforward carries source cohomology to base cohomology
in every degree, naturally in the abelian sheaf. -/
def etaleCohomologyPushforwardIso (n : ℕ) :
    etaleCohomologyFunctor X n ≅ (P) ⋙ etaleCohomologyFunctor S n := by
  let adj := Scheme.etalePullbackPushforwardAdj p AddCommGrpCat.{u}
  let Z := AddCommGrpCat.of (ULift.{u} ℤ)
  let Zₛ := (constantSheaf S.smallEtaleTopology AddCommGrpCat.{u}).obj Z
  let e := (etalePullbackConstantNatIso p).app Z
  let adjIso : extFunctorObj ((L).obj Zₛ) n ≅ (P) ⋙ etaleCohomologyFunctor S n :=
    NatIso.ofComponents (fun _ ↦ adj.extEquiv.toAddCommGrpIso) (by
      intro F G a
      ext z
      exact adj.extEquiv_naturality_right₀ z a)
  exact (extFunctor n).mapIso e.op ≪≫ adjIso

/-- The all-degree cohomology comparison as an additive equivalence. -/
def etaleCohomologyPushforwardEquiv (n : ℕ) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleCohomologyFunctor X n).obj F ≃+ (etaleCohomologyFunctor S n).obj ((P).obj F) :=
  ((etaleCohomologyPushforwardIso p n).app F).addCommGroupIsoToAddEquiv

theorem etaleCohomologyPushforwardEquiv_naturality (n : ℕ)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (a : F ⟶ G)
    (z : (etaleCohomologyFunctor X n).obj F) :
    etaleCohomologyPushforwardEquiv p n G ((etaleCohomologyFunctor X n).map a z) =
      (etaleCohomologyFunctor S n).map ((P).map a) (etaleCohomologyPushforwardEquiv p n F z) :=
  ConcreteCategory.congr_hom ((etaleCohomologyPushforwardIso p n).hom.naturality a) z

end

end HodgeConjecture
