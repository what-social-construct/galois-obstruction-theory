module

public import GaloisObstructionTheory.Hodge.SheafCohomology.ClopenSheaf
public import GaloisObstructionTheory.Hodge.SheafCohomology.DisjointCover
public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleClopenCover
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

@[expose] public section

/-!
# The clopen sheaf square on a collision scheme

Every test scheme on the small étale site is covered by the two clopen
pullbacks. Their overlap has the empty cover, so taking sections gives a
product. The comparison to the sum of the localized restrictions carries
the sheaf projector to identity on the diagonal and zero on the residual.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

/-- Sections over an étale test scheme split by restriction to a pair of
complementary open immersions. -/
def etaleSheafSectionsProductOfClopen {S U V : Scheme.{u}}
    (i : U ⟶ S) (j : V ⟶ S) [IsOpenImmersion i] [IsOpenImmersion j]
    (hcompl : IsCompl (Set.range i) (Set.range j))
    {R : Type u} [CommRing R] (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} R))
    (W : S.Etale) : IsLimit (BinaryFan.mk
      (F.obj.map (prod.snd : Scheme.Etale.mk i ⨯ W ⟶ W).op)
      (F.obj.map (prod.snd : Scheme.Etale.mk j ⨯ W ⟶ W).op)) := by
  let a : Scheme.Etale.mk i ⨯ W ⟶ W := prod.snd
  let b : Scheme.Etale.mk j ⨯ W ⟶ W := prod.snd
  let : Mono a := etaleProdSnd_mono W i
  let : Mono b := etaleProdSnd_mono W j
  exact isLimitSheafBinaryFanOfDisjointCover S.smallEtaleTopology F a b
    (etaleClopenCover i j hcompl W) (IsPullback.of_hasPullback a b)
    (etaleClopenCover_emptyOverlap i j hcompl W)

namespace CollisionSchemeDecomposition

variable {X Y : Scheme.{u}} {f : X ⟶ Y} (D : CollisionSchemeDecomposition f)
  {R : Type u} [CommRing R]

/-- The diagonal inclusion as an object of the collision's small étale site. -/
abbrev diagonalEtaleObject : (collisionSpace f).Etale :=
  Scheme.Etale.mk D.diagonalInclusion

/-- The residual inclusion as an object of the collision's small étale site. -/
abbrev offDiagonalEtaleObject : (collisionSpace f).Etale :=
  Scheme.Etale.mk D.offDiagonalInclusion

variable (F : Sheaf (Scheme.smallEtaleTopology (collisionSpace f)) (ModuleCat.{u} R))

/-- Sections over each étale test scheme split by restriction to the two
clopen pullbacks. -/
def etaleSheafSectionsProduct (W : (collisionSpace f).Etale) : IsLimit (BinaryFan.mk
    (F.obj.map (prod.snd : D.diagonalEtaleObject ⨯ W ⟶ W).op)
    (F.obj.map (prod.snd : D.offDiagonalEtaleObject ⨯ W ⟶ W).op)) :=
  etaleSheafSectionsProductOfClopen D.diagonalInclusion D.offDiagonalInclusion
    D.isCompl_range_inclusions F W

/-- The global comparison whose projections are restriction to the two
clopen components. -/
def etaleSheafSumIso :
    F ≅ pushforwardLocalizedRestriction F D.diagonalEtaleObject ⊞
      pushforwardLocalizedRestriction F D.offDiagonalEtaleObject :=
  sheafRestrictionSumIso F _ _ (D.etaleSheafSectionsProduct F)

/-- The endomorphism of the étale sheaf keeping its diagonal restriction. -/
def etaleSheafProjector : F ⟶ F :=
  sheafRestrictionProjector F _ _ (D.etaleSheafSectionsProduct F)

theorem etaleSheafProjector_idempotent :
    D.etaleSheafProjector F ≫ D.etaleSheafProjector F = D.etaleSheafProjector F :=
  sheafRestrictionProjector_idempotent F _ _ (D.etaleSheafSectionsProduct F)

/-- The sheaf square of the manuscript for the diagonal and residual
components of the collision scheme. -/
theorem etaleSheafProjector_square :
    D.etaleSheafProjector F ≫ (D.etaleSheafSumIso F).hom =
      (D.etaleSheafSumIso F).hom ≫ biprod.map (𝟙 _) 0 :=
  sheafRestrictionProjector_square F _ _ (D.etaleSheafSectionsProduct F)

end CollisionSchemeDecomposition

end

end HodgeConjecture
