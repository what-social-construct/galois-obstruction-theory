module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleCohomologyComparison
import all Mathlib.CategoryTheory.Sites.Equivalence

public section

/-!
# Underlying abelian sheaves and étale pushforward

Both functors evaluate on the same localized test scheme. Forgetting
the scalar action therefore commutes with étale pushforward.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

variable {Y S : Scheme.{u}} (p : Y ⟶ S) [Etale p] (R : Type u) [CommRing R]

local notation "forgetAb" => forget₂ (ModuleCat R) AddCommGrpCat

/-- The module pushforward and the abelian pushforward have the same
underlying abelian sheaf. -/
def etalePushforwardUnderlyingAbelianIso :
    Scheme.etalePushforward p (ModuleCat.{u} R) ⋙ sheafCompose S.smallEtaleTopology (forgetAb) ≅
      sheafCompose Y.smallEtaleTopology (forgetAb) ⋙
        Scheme.etalePushforward p AddCommGrpCat.{u} := by
  refine NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ (Iso.refl _)) ?_
  intro F G a
  apply ObjectProperty.hom_ext
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end

end HodgeConjecture
