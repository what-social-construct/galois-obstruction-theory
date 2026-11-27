module

public import GaloisObstructionTheory.Hodge.Collision.ArtinianModuleFibers
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# Naturality of the module decomposition over the residue fields

A linear map induces the tensor product of the identity with that map
on each residue field fiber. Scalar multiplication on a fiber is determined
by the residue of the scalar at its point.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry
open scoped TensorProduct

noncomputable section

universe u v w

variable (A : Type u) [CommRing A] [IsArtinianRing A] [_root_.IsReduced A]
  {M : Type v} [AddCommGroup M] [Module A M]
  {N : Type w} [AddCommGroup N] [Module A N]

local notation "X" => Spec (CommRingCat.of A)

attribute [local instance] affineResidueAlgebra

/-- Taking the product of residue fibers intertwines every linear map with
its coordinatewise extension of scalars. -/
theorem artinianModuleFiberEquiv_natural (f : M →ₗ[A] N) :
    (artinianModuleFiberEquiv A N).toLinearMap ∘ₗ f =
      LinearMap.piMap (fun x : X ↦ f.lTensor ↥((X).residueField x)) ∘ₗ
        (artinianModuleFiberEquiv A M).toLinearMap := by
  apply LinearMap.ext
  intro m
  funext x
  change artinianModuleFiberEquiv A N (f m) x =
    f.lTensor _ (artinianModuleFiberEquiv A M m x)
  simp only [artinianModuleFiberEquiv_apply, LinearMap.lTensor_tmul]

/-- A scalar acting on a module acts in the fiber by its residue at the point. -/
theorem artinianModuleFiberEquiv_smul_apply (a : A) (m : M) (x : X) :
    artinianModuleFiberEquiv A M (a • m) x = (affineResidueEvaluation A x a) ⊗ₜ[A] m := by
  rw [artinianModuleFiberEquiv_apply, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rfl

end

end HodgeConjecture
