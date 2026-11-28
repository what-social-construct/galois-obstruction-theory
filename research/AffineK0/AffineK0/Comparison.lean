module

public import AffineK0.Clopen
public import AffineK0.Reassembly
public import GaloisObstructionTheory.Hodge.Collision.CollisionResidueProduct

@[expose] public section

/-!
# The residue-family quotient and the Grothendieck group of perfect sheaves

The comparison sends an actual family to its reassembled, sheafified complex.
Both geometric clopens act on the affine presentation by extension and
restriction of scalars along their quotient rings.
-/

namespace HodgeConjecture.AffineK0

open AlgebraicGeometry CategoryTheory
open Stacks.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

noncomputable section

universe u
attribute [local instance 10000] HasDerivedCategory.standard
variable (A : Type u) [CommRing A] [IsArtinianRing A] [_root_.IsReduced A]
local notation "Y" => Spec (CommRingCat.of A)

/-- The integral residue-family group is the triangulated Grothendieck group
of the category of perfect complexes of sheaves on the affine scheme. -/
def residueFamilyEquiv : ResiduePerfectK0.K0 (fun x : Y ↦ ↥((Y).residueField x)) ≃+ Pretriangulated.K0 (PerfectDerivedCategory Y) :=
  (familyRingEquiv A).trans (affineEulerEquiv A).symm

/-- On a generator the comparison takes the actual class of the derived
sheafification of the reassembled bounded projective complex. -/
@[simp] theorem residueFamilyEquiv_ofFamily (F : ResiduePerfectK0.Family (fun x : Y ↦ ↥((Y).residueField x))) :
    residueFamilyEquiv A (ResiduePerfectK0.ofFamily F) =
      Pretriangulated.K0.cls (sheafifiedReassembly A F) := by
  apply (schemeRankEquiv A).injective
  funext x
  rw [schemeRankEquiv_cls_sheafifiedReassembly]
  change ringRankEquiv A (affineEulerEquiv A ((affineEulerEquiv A).symm _)) x = _
  rw [AddEquiv.apply_symm_apply]
  exact (congrFun (ringRankEquiv_familyRingEquiv A (ResiduePerfectK0.ofFamily F)) x).trans
    (ResiduePerfectK0.eulerRanks_ofFamily _ F x)

/-- The values on sheafified families uniquely determine the comparison. -/
theorem residueFamilyEquiv_unique
    (f : ResiduePerfectK0.K0 (fun x : Y ↦ ↥((Y).residueField x)) →+ Pretriangulated.K0 (PerfectDerivedCategory Y))
    (h : ∀ F, f (ResiduePerfectK0.ofFamily F) = Pretriangulated.K0.cls (sheafifiedReassembly A F)) :
    f = (residueFamilyEquiv A).toAddMonoidHom := by
  apply ResiduePerfectK0.hom_ext
  intro F
  exact (h F).trans (residueFamilyEquiv_ofFamily A F).symm

/-- The classes of sheafified residue families determine additive maps on scheme K₀. -/
theorem hom_ext_sheafifiedReassembly {B : Type*} [AddCommGroup B]
    {f g : Pretriangulated.K0 (PerfectDerivedCategory Y) →+ B}
    (h : ∀ F, f (Pretriangulated.K0.cls (sheafifiedReassembly A F)) =
      g (Pretriangulated.K0.cls (sheafifiedReassembly A F))) : f = g := by
  have hf : f.comp (residueFamilyEquiv A).toAddMonoidHom = g.comp (residueFamilyEquiv A).toAddMonoidHom := by
    apply ResiduePerfectK0.hom_ext
    intro F
    simpa only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, residueFamilyEquiv_ofFamily] using h F
  apply AddMonoidHom.ext
  intro z
  obtain ⟨w, rfl⟩ := (residueFamilyEquiv A).surjective z
  exact DFunLike.congr_fun hf w

/-- On the affine presentation, the clopen action extends scalars to
the quotient by `1-e` and then restricts scalars. -/
def schemeClopenAction (e : A) (he : IsIdempotentElem e) :
    Pretriangulated.K0 (PerfectDerivedCategory Y) →+ Pretriangulated.K0 (PerfectDerivedCategory Y) :=
  (affineEulerEquiv A).symm.toAddMonoidHom.comp
    ((ringClopenAction A e he).comp (affineEulerEquiv A).toAddMonoidHom)

/-- The family comparison commutes with pullback and extension by zero along
each clopen, as computed on finite projective representatives. -/
theorem residueFamilyEquiv_clopen (e : A) (he : IsIdempotentElem e) (z : ResiduePerfectK0.K0 (fun x : Y ↦ ↥((Y).residueField x))) :
    residueFamilyEquiv A (ResiduePerfectK0.clopenProjector _ (clopenSupport A e) z) =
      schemeClopenAction A e he (residueFamilyEquiv A z) := by
  apply (affineEulerEquiv A).injective
  simpa [residueFamilyEquiv, schemeClopenAction] using familyRingEquiv_clopen A e he z

section Collision

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L]
local notation "C" => CollisionAlgebra K L
local notation "X" => Spec (CommRingCat.of (CollisionAlgebra K L))
local notation "eΔ" => finiteSeparableDiagonalIdempotent K L
attribute [local instance] CollisionResidues.artinianRing CollisionResidues.reducedRing

/-- The geometric diagonal inclusion acts by the diagonal family projector. -/
theorem residueFamilyEquiv_diagonal
    (z : ResiduePerfectK0.K0 (fun x : X ↦ ↥((X).residueField x))) :
    residueFamilyEquiv C (ResiduePerfectK0.clopenProjector _
      (Set.range (affineCollisionSpecDiagonalInclusion K L)) z) =
      schemeClopenAction C eΔ (finiteSeparableDiagonalIdempotent_isIdempotent K L)
        (residueFamilyEquiv C z) := by
  simpa only [clopenSupport_diagonal] using
    residueFamilyEquiv_clopen C eΔ (finiteSeparableDiagonalIdempotent_isIdempotent K L) z

/-- The geometric residual inclusion acts by the complementary family projector. -/
theorem residueFamilyEquiv_residual
    (z : ResiduePerfectK0.K0 (fun x : X ↦ ↥((X).residueField x))) :
    residueFamilyEquiv C (ResiduePerfectK0.clopenProjector _
      (Set.range (affineCollisionSpecResidualInclusion K L)) z) =
      schemeClopenAction C (1 - eΔ) (finiteSeparableDiagonalIdempotent_isIdempotent K L).one_sub
        (residueFamilyEquiv C z) := by
  simpa only [clopenSupport_residual] using
    residueFamilyEquiv_clopen C (1 - eΔ) (finiteSeparableDiagonalIdempotent_isIdempotent K L).one_sub z

/-- On sheaf-defined virtual classes the diagonal and residual actions sum to the identity. -/
theorem schemeClopenAction_diagonal_add_residual (z : Pretriangulated.K0 (PerfectDerivedCategory X)) :
    schemeClopenAction C eΔ (finiteSeparableDiagonalIdempotent_isIdempotent K L) z +
      schemeClopenAction C (1 - eΔ) (finiteSeparableDiagonalIdempotent_isIdempotent K L).one_sub z = z := by
  obtain ⟨w, rfl⟩ := (residueFamilyEquiv C).surjective z
  rw [← residueFamilyEquiv_diagonal, ← residueFamilyEquiv_residual, ← map_add,
    ← (affineCollisionSpecRanges_isCompl K L).compl_eq]
  exact congrArg (residueFamilyEquiv C) (ResiduePerfectK0.clopenProjector_add_compl _ _ _)

end Collision
end
end HodgeConjecture.AffineK0
