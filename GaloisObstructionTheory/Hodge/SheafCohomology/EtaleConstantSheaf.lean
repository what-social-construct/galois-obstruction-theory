module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleLocalization
public import GaloisObstructionTheory.Hodge.SheafCohomology.PointFiberComparison

@[expose] public section

/-!
# Constant sheaves on the localized small étale site

The two descriptions of the small étale site over an étale object give the
same constant sheaf functor. In particular every lifted stalk of the
localized constant sheaf is identified with the coefficient module.
-/

set_option autoImplicit false

namespace AlgebraicGeometry.Scheme

open CategoryTheory CategoryTheory.Limits GrothendieckTopology

universe u

noncomputable section

variable {U S : Scheme.{u}} (f : U ⟶ S) [AlgebraicGeometry.Etale f]
  (R : Type u) [CommRing R]

instance etaleLocalizationHasSheafify :
    HasSheafify (S.smallEtaleTopology.over (Etale.mk f)) (ModuleCat.{u} R) := by
  let : (etaleLocalization f).symm.inverse.IsDenseSubsite
      U.smallEtaleTopology (S.smallEtaleTopology.over (Etale.mk f)) := by
    change (etaleLocalization f).functor.IsDenseSubsite
      U.smallEtaleTopology (S.smallEtaleTopology.over (Etale.mk f))
    infer_instance
  exact (etaleLocalization f).symm.hasSheafify (S.smallEtaleTopology.over (Etale.mk f))
    U.smallEtaleTopology (ModuleCat.{u} R)

/-- The localization equivalence carries the constant sheaf functor on
`U` to the constant sheaf functor on the slice small étale site. -/
def etaleLocalizationConstantSheafIso :
    constantSheaf U.smallEtaleTopology (ModuleCat.{u} R) ⋙
        (etaleLocalizationSheafEquiv f (ModuleCat.{u} R)).functor ≅
      constantSheaf (S.smallEtaleTopology.over (Etale.mk f)) (ModuleCat.{u} R) := by
  let h := terminalIsTerminal (C := U.Etale)
  let h' := h.isTerminalObj (etaleLocalization f).functor (⊤_ U.Etale)
  exact ((constantSheafAdj U.smallEtaleTopology (ModuleCat.{u} R) h).comp
    (etaleLocalizationSheafEquiv f (ModuleCat.{u} R)).toAdjunction).leftAdjointUniq
      (constantSheafAdj (S.smallEtaleTopology.over (Etale.mk f)) (ModuleCat.{u} R) h')

/-- A lifted stalk of the localized constant sheaf is its coefficient module. -/
def etaleLocalizationConstantSheafLiftedStalkIso
    (Φ : S.smallEtaleTopology.Point.{u}) (x : Φ.fiber.obj (Etale.mk f)) (M : ModuleCat.{u} R) :
    (Φ.over x).sheafFiber.obj
      ((etaleLocalizationSheafEquiv f (ModuleCat.{u} R)).functor.obj
        ((constantSheaf U.smallEtaleTopology (ModuleCat.{u} R)).obj M)) ≅ M :=
  (Φ.over x).sheafFiber.mapIso ((etaleLocalizationConstantSheafIso f R).app M) ≪≫
    HodgeConjecture.constantSheafFiberIso (Φ.over x) M

/-- Transport of a geometric lift preserves the constant coefficients. -/
theorem etaleLocalizationConstantSheafLiftedStalkIso_point_naturality
    {Φ Ψ : S.smallEtaleTopology.Point.{u}} (g : Ψ ⟶ Φ) (x : Φ.fiber.obj (Etale.mk f))
    (M : ModuleCat.{u} R) :
    (HodgeConjecture.pointOverHom Φ g x).sheafFiber.app
        ((etaleLocalizationSheafEquiv f (ModuleCat.{u} R)).functor.obj
          ((constantSheaf U.smallEtaleTopology (ModuleCat.{u} R)).obj M)) ≫
      (etaleLocalizationConstantSheafLiftedStalkIso f R Ψ (g.hom.app _ x) M).hom =
    (etaleLocalizationConstantSheafLiftedStalkIso f R Φ x M).hom := by
  let t := HodgeConjecture.pointOverHom Φ g x
  let c := (etaleLocalizationConstantSheafIso f R).app M
  change t.sheafFiber.app _ ≫ (Ψ.over (g.hom.app _ x)).sheafFiber.map c.hom ≫
      (HodgeConjecture.constantSheafFiberIso (Ψ.over (g.hom.app _ x)) M).hom =
    (Φ.over x).sheafFiber.map c.hom ≫ (HodgeConjecture.constantSheafFiberIso (Φ.over x) M).hom
  rw [← Category.assoc, ← t.sheafFiber.naturality, Category.assoc,
    HodgeConjecture.constantSheafFiberIso_point_naturality (Φ.over x) t M]

end

end AlgebraicGeometry.Scheme
