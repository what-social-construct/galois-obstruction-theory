module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Unramified.Basic

@[expose] public section

/-!
# Square-zero test points of an unramified affine scheme

On a Hodge test with base algebra `B` and free module `ι → B`, the points of a
formally unramified affine scheme are determined by their reductions to `B`.
The split inclusion of `B` supplies the inverse to reduction.
-/

namespace HodgeConjecture.HodgeDiagonal

universe u v w

open TrivSqZeroExt

variable {k C : Type u} [CommRing k] [CommRing C] [Algebra k C]
  [Algebra.FormallyUnramified k C] (B : Type v) [CommRing B] [Algebra k B] (ι : Type w)

/-- Reduction of a square-zero test point has a unique lift, given by scalar inclusion. -/
def squareZeroPointEquiv :
    (C →ₐ[k] TrivSqZeroExt B (ι → B)) ≃ (C →ₐ[k] B) where
  toFun f := (fstHom k B (ι → B)).comp f
  invFun g := (inlAlgHom k B (ι → B)).comp g
  left_inv f := by
    apply Algebra.FormallyUnramified.ext' (fstHom B B (ι → B)).toRingHom
    · exact ⟨2, kerIdeal_sq B (ι → B)⟩
    · intro x
      rfl
  right_inv _ := rfl

end HodgeConjecture.HodgeDiagonal
