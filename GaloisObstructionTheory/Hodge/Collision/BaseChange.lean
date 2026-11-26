module

public import GaloisObstructionTheory.Hodge.Collision.EtaleDecomposition
public import Mathlib.AlgebraicGeometry.Restrict

@[expose] public section

/-!
# Base change of the collision diagonal and its complement

The relative self-product after base change identifies with the base change
of the original self-product. The two relative diagonals form a Cartesian
square. For a separated étale morphism, the off-diagonal open comes from
pulling back the clopen complement.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

variable {X S T : Scheme.{u}} (f : X ⟶ S) (t : T ⟶ S)

/-- The relative self-product after base change is the base change of the
original self-product. -/
def collisionSpaceBaseChangeIso :
    collisionSpace (pullback.fst t f) ≅ pullback (collisionSnd f ≫ f) t :=
  diagonalObjPullbackFstIso t f

/-- The projection from the base-changed collision space. -/
def collisionSpaceBaseChangeMap :
    collisionSpace (pullback.fst t f) ⟶ collisionSpace f :=
  (collisionSpaceBaseChangeIso f t).hom ≫ pullback.fst _ _

/-- Manuscript §4's scheme square for the two relative diagonals. -/
theorem collisionDiagonal_baseChange_isPullback :
    IsPullback (pullback.snd t f) (collisionDiagonal (pullback.fst t f))
      (collisionDiagonal f) (collisionSpaceBaseChangeMap f t) := by
  let e := collisionSpaceBaseChangeIso f t
  let toBase := e.hom ≫ pullback.snd (collisionSnd f ≫ f) t
  have bottom : IsPullback (collisionSpaceBaseChangeMap f t) toBase (collisionSnd f ≫ f) t := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ e rfl rfl
    simpa only [collisionSpaceBaseChangeMap, toBase, e, Category.assoc] using
      congrArg (e.hom ≫ ·) (pullback.condition (f := collisionSnd f ≫ f) (g := t))
  have outer : IsPullback (pullback.snd t f) (collisionDiagonal (pullback.fst t f) ≫ toBase)
      (collisionDiagonal f ≫ collisionSnd f ≫ f) t := by
    simpa only [toBase, e, collisionSpaceBaseChangeIso, Category.assoc,
      diagonalObjPullbackFstIso_hom_snd, pullback.diagonal_fst_assoc, pullback.diagonal_snd_assoc] using
      (IsPullback.of_hasPullback t f).flip
  refine outer.of_bot ?_ bottom
  apply pullback.hom_ext <;>
    simp [collisionSpaceBaseChangeMap, collisionSpaceBaseChangeIso, Category.assoc]

/-- The residual open of the base-changed morphism is the preimage of the
original residual open. -/
theorem collisionOffDiagonalOpen_baseChange [IsSeparated f] [Etale f] :
    collisionOffDiagonalOpen (pullback.fst t f) =
      (collisionSpaceBaseChangeMap f t) ⁻¹ᵁ collisionOffDiagonalOpen f := by
  have square := collisionDiagonal_baseChange_isPullback f t
  have rangeEq : (collisionDiagonal (pullback.fst t f)).opensRange =
      (collisionSpaceBaseChangeMap f t) ⁻¹ᵁ (collisionDiagonal f).opensRange := by
    let projection := pullback.snd (collisionDiagonal f) (collisionSpaceBaseChangeMap f t)
    calc
      _ = (square.isoPullback.hom ≫ projection).opensRange := by
        apply TopologicalSpace.Opens.ext
        exact congrArg (fun g : pullback t f ⟶ collisionSpace (pullback.fst t f) => Set.range g)
          square.isoPullback_hom_snd.symm
      _ = projection.opensRange := Scheme.Hom.opensRange_comp_of_isIso _ _
      _ = _ := Scheme.Hom.opensRange_pullbackSnd _ _
  apply TopologicalSpace.Opens.ext
  change ((collisionDiagonal (pullback.fst t f)).opensRange :
    Set (collisionSpace (pullback.fst t f)))ᶜ =
      (collisionSpaceBaseChangeMap f t) ⁻¹' ((collisionDiagonal f).opensRange : Set (collisionSpace f))ᶜ
  rw [rangeEq]
  rfl

/-- The scheme of the residual open is the pullback along the comparison
map of collision spaces. -/
def collisionOffDiagonalBaseChangeIso [IsSeparated f] [Etale f] :
    pullback (collisionSpaceBaseChangeMap f t) (collisionOffDiagonalOpen f).ι ≅
      (collisionOffDiagonalOpen (pullback.fst t f) : Scheme) :=
  pullbackRestrictIsoRestrict _ _ ≪≫ eqToIso (congrArg
    (fun U : (collisionSpace (pullback.fst t f)).Opens => (U : Scheme))
    (collisionOffDiagonalOpen_baseChange f t).symm)

end

end HodgeConjecture
