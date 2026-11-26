module

public import GaloisObstructionTheory.Hodge.Collision.EtaleDecomposition
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

@[expose] public section

/-!
# Diagonal rigidity for separated étale morphisms

The actual clopen residual of a separated étale morphism is empty exactly
when the relative diagonal is an isomorphism. This is equivalent to the
morphism being a monomorphism or an open immersion. Surjectivity then gives
an isomorphism with the target.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [Etale f]

/-- The residual scheme is empty exactly when the relative diagonal covers
the collision space. -/
theorem isEmpty_collisionOffDiagonalScheme_iff_isIso_diagonal :
    IsEmpty (collisionOffDiagonalOpen f : Scheme) ↔ IsIso (collisionDiagonal f) := by
  change IsEmpty ↥(collisionOffDiagonalOpen f) ↔ IsIso (collisionDiagonal f)
  constructor
  · intro h
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    apply TopologicalSpace.Opens.ext
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    exact h.false ⟨x, hx⟩
  · intro h
    have rangeEq := Scheme.Hom.opensRange_of_isIso (collisionDiagonal f)
    refine ⟨fun x => ?_⟩
    have hx : x.1 ∉ (collisionDiagonal f).opensRange := x.2
    exact hx (by simp [rangeEq])

/-- A separated étale morphism with empty residual is a monomorphism, and
every monomorphism has empty residual in this decomposition. -/
theorem isEmpty_collisionOffDiagonalScheme_iff_mono :
    IsEmpty (collisionOffDiagonalOpen f : Scheme) ↔ Mono f :=
  (isEmpty_collisionOffDiagonalScheme_iff_isIso_diagonal f).trans (pullback.isIso_diagonal_iff f)

/-- Empty residual is equivalent to being an open immersion. -/
theorem isEmpty_collisionOffDiagonalScheme_iff_isOpenImmersion :
    IsEmpty (collisionOffDiagonalOpen f : Scheme) ↔ IsOpenImmersion f := by
  rw [isEmpty_collisionOffDiagonalScheme_iff_mono f]
  exact ⟨fun _ => IsOpenImmersion.of_flat_of_mono f, fun _ => inferInstance⟩

/-- For a surjective separated étale morphism, empty residual is equivalent
to being an isomorphism with the target. -/
theorem isEmpty_collisionOffDiagonalScheme_iff_isIso [Surjective f] :
    IsEmpty (collisionOffDiagonalOpen f : Scheme) ↔ IsIso f := by
  rw [isEmpty_collisionOffDiagonalScheme_iff_isOpenImmersion f,
    isIso_iff_isOpenImmersion_and_surjective f]
  exact ⟨fun h => ⟨h, inferInstance⟩, And.left⟩

end HodgeConjecture
