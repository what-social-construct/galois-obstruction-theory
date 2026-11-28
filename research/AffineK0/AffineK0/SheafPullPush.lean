module

public import GaloisObstructionTheory.Hodge.Collision.ArtinianResidueProduct
public import GaloisObstructionTheory.Hodge.Realization.Chow.ClopenProjectiveComplex
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTilde

@[expose] public noncomputable section

/-! # Pullback and pushforward of associated sheaves on an affine scheme

For a homomorphism of commutative rings, geometric pullback followed by
pushforward of an associated sheaf agrees with extension followed by
restriction of scalars. The comparison is natural on modules and on
cochain complexes. For a clopen quotient it describes extension by zero
from the selected open and closed subscheme.
-/

namespace HodgeConjecture.AffineK0

open AlgebraicGeometry CategoryTheory

universe u

variable (R S : CommRingCat.{u}) (f : R ⟶ S)

/-- The geometric push-pull functor on associated sheaves in affine module coordinates. -/
def sheafPullPushIso :
    (tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map f)) ⋙ Scheme.Modules.pushforward (Spec.map f) ≅
      ModuleCat.extendScalars f.hom ⋙ (ModuleCat.restrictScalars f.hom ⋙ tilde.functor R) :=
  Functor.isoWhiskerRight (pullbackTildeIso R S f) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pushforwardTildeIso R S f)

/-- The comparison commutes with each differential and with cochain maps. -/
def cochainSheafPullPushIso :
    ((tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map f)) ⋙
      Scheme.Modules.pushforward (Spec.map f)).mapHomologicalComplex (.up ℤ) ≅
      (ModuleCat.extendScalars f.hom ⋙
        (ModuleCat.restrictScalars f.hom ⋙ tilde.functor R)).mapHomologicalComplex (.up ℤ) :=
  NatIso.mapHomologicalComplex (sheafPullPushIso R S f) (.up ℤ)

variable (A : Type u) [CommRing A]

/-- The inclusion of the summand on which the idempotent acts as one. -/
abbrev clopenInclusion (e : A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {1 - e})))

theorem clopenInclusion_isOpenImmersion (e : A) (he : IsIdempotentElem e) :
    IsOpenImmersion (clopenInclusion A e) := by
  let := IsLocalization.Away.quotient_of_isIdempotentElem he
  exact IsOpenImmersion.of_isLocalization e

theorem clopenInclusion_isClosedImmersion (e : A) : IsClosedImmersion (clopenInclusion A e) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- A point belongs to the image precisely when the residue of e is one. -/
theorem mem_range_clopenInclusion_iff (e : A) (he : IsIdempotentElem e)
    (x : Spec (CommRingCat.of A)) :
    x ∈ Set.range (clopenInclusion A e) ↔ affineResidueEvaluation A x e = 1 := by
  let := IsLocalization.Away.quotient_of_isIdempotentElem he
  change x ∈ Set.range (PrimeSpectrum.comap (algebraMap A (A ⧸ Ideal.span {1-e}))) ↔ _
  rw [PrimeSpectrum.localization_away_comap_range _ e]
  change e ∉ x.asIdeal ↔ _
  rw [← affineResidueEvaluation_eq_zero_iff]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map (affineResidueEvaluation A x)) with h | h <;> simp [h]

local instance tilde_unbundled_preservesZero :
    (tilde.functor (CommRingCat.of A) : ModuleCat.{u} A ⥤ (Spec (CommRingCat.of A)).Modules).PreservesZeroMorphisms :=
  ⟨fun _ _ ↦ tilde.map_zero (R := CommRingCat.of A)⟩

/-- For a clopen quotient, ordinary geometric pullback and pushforward of the
associated sheaf complex are computed by the bounded representative used
in the fiber-rank calculation. -/
def clopenCochainPullPushIso (e : A) (Q : CochainComplex (ModuleCat.{u} A) ℤ) :
    (((tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.pullback (clopenInclusion A e)) ⋙
      Scheme.Modules.pushforward (clopenInclusion A e)).mapHomologicalComplex (.up ℤ)).obj Q ≅
    ((tilde.functor (CommRingCat.of A)).mapHomologicalComplex (.up ℤ)).obj
      (ClopenProjectiveComplex.pullPush A e Q) :=
  (cochainSheafPullPushIso _ _ (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {1 - e})))).app Q

end HodgeConjecture.AffineK0
