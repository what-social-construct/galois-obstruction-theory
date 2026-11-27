module

public import GaloisObstructionTheory.Hodge.Collision.ArtinianResidueProduct
public import Mathlib.LinearAlgebra.TensorProduct.Pi

@[expose] public section

/-!
# Modules over a reduced Artinian ring in residue-field coordinates

The coordinate ring is the finite product of its scheme residue fields.
Tensoring this product with an arbitrary module recovers the module as the
product of its fibers. Each residue field carries the scalar action given
by affine evaluation.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry
open scoped TensorProduct

noncomputable section

universe u v

variable (A : Type u) [CommRing A] [IsArtinianRing A] [_root_.IsReduced A]
  (M : Type v) [AddCommGroup M] [Module A M]

local notation "X" => Spec (CommRingCat.of A)

attribute [local instance] affineResidueAlgebra

/-- Express a module as the product of its fibers over all points of the affine scheme. -/
def artinianModuleFiberEquiv : M ≃ₗ[A] ((x : X) → ((X).residueField x) ⊗[A] M) := by
  classical
  letI : Fintype (X) := Fintype.ofFinite (PrimeSpectrum A)
  exact (TensorProduct.lid A M).symm ≪≫ₗ
    TensorProduct.congr (artinianResidueProductAlgEquiv A A).toLinearEquiv (LinearEquiv.refl A M) ≪≫ₗ
    TensorProduct.piLeft A M (fun x : X ↦ ↥((X).residueField x))

/-- The coordinate at a point is the canonical map to the scalar extension of the module. -/
@[simp] theorem artinianModuleFiberEquiv_apply (m : M) (x : X) :
    artinianModuleFiberEquiv A M m x = (1 : (X).residueField x) ⊗ₜ[A] m := by
  simp [artinianModuleFiberEquiv]

end

end HodgeConjecture
