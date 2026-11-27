module

public import GaloisObstructionTheory.Hodge.Collision.ArtinianResidueProduct
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Lift

@[expose] public section

/-!
# Recovering a residue module from a product of modules

For a reduced Artinian ring, scalar extension to a residue field recovers the
corresponding factor of a product of modules over the residue fields. Evaluation
on pure tensors and extension by zero describe the two directions.
-/

set_option autoImplicit false

namespace HodgeConjecture.ResidueFiberReassembly

open AlgebraicGeometry
open scoped TensorProduct

noncomputable section

universe u v

variable (A : Type u) [CommRing A]

local notation "X" => Spec (CommRingCat.of A)

attribute [local instance] affineResidueAlgebra

variable (F : (y : Spec (CommRingCat.of A)) →
  ModuleCat.{v} ((Spec (CommRingCat.of A)).residueField y))

/-- The coordinate ring acts on each residue module by evaluation at its point. -/
@[instance_reducible] def restrictModule (y : X) : Module A (F y) :=
  Module.compHom (F y) (algebraMap A ((X).residueField y))

attribute [local instance] restrictModule

/-- Project to the specified point, then extend this linear map to the residue field. -/
def evaluation (x : X) : ((X).residueField x ⊗[A] ((y : X) → F y)) →ₗ[(X).residueField x] F x :=
  letI : IsScalarTower A ((X).residueField x) (F x) :=
    IsScalarTower.of_algebraMap_smul (R := A) (A := ↥((X).residueField x)) (M := ↥(F x)) fun _ _ ↦ rfl
  (LinearMap.proj (R := A) (φ := fun y : X ↦ ↥(F y)) x).liftBaseChange ((X).residueField x)

@[simp] theorem evaluation_tmul (x : X) (a : (X).residueField x) (m : (y : X) → F y) :
    evaluation A F x (a ⊗ₜ[A] m) = a • m x := rfl

variable [IsArtinianRing A] [_root_.IsReduced A]

open Classical in
private theorem tmul_single (x : X) (a : (X).residueField x) (m : (y : X) → F y) :
    (1 : (X).residueField x) ⊗ₜ[A] Pi.single x (a • m x) = a ⊗ₜ[A] m := by
  let b := (artinianResidueProductEquiv A).symm (Pi.single x a)
  have hb (y : X) : algebraMap A ((X).residueField y) b = (Pi.single x a : (z : X) → (X).residueField z) y := by
    change affineResidueEvaluation A y b = _
    rw [← artinianResidueProductEquiv_apply]
    exact congrFun ((artinianResidueProductEquiv A).apply_symm_apply _) y
  have hm : b • m = Pi.single x (a • m x) := by
    funext y
    change algebraMap A ((X).residueField y) b • m y = _
    rw [hb]
    by_cases hy : y = x
    · subst y
      simp
    · simp [Pi.single_eq_of_ne hy]
  rw [← hm, ← TensorProduct.smul_tmul]
  congr 1
  rw [Algebra.smul_def, hb]
  simp

open Classical in
/-- Tensoring the inclusion of one factor is a left inverse to evaluation at its point. -/
theorem single_leftInverse (x : X) :
    Function.LeftInverse (fun w : F x ↦ (1 : (X).residueField x) ⊗ₜ[A] Pi.single x w)
      (evaluation A F x) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a m => exact tmul_single A F x a m
  | add z w hz hw => simp [Pi.single_add, TensorProduct.tmul_add, hz, hw]

/-- The residue fiber of the product is the original module at the chosen point. -/
def equiv (x : X) : ((X).residueField x ⊗[A] ((y : X) → F y)) ≃ₗ[(X).residueField x] F x := by
  classical
  refine LinearEquiv.ofBijective (evaluation A F x) ⟨(single_leftInverse A F x).injective, ?_⟩
  intro w
  exact ⟨1 ⊗ₜ[A] Pi.single x w, by simp⟩

@[simp] theorem equiv_tmul (x : X) (a : (X).residueField x) (m : (y : X) → F y) :
    equiv A F x (a ⊗ₜ[A] m) = a • m x := rfl

open Classical in
/-- The inverse sends a vector to the scalar extension of its extension by zero. -/
theorem equiv_symm_apply (x : X) (w : F x) :
    (equiv A F x).symm w = (1 : (X).residueField x) ⊗ₜ[A] Pi.single x w := by
  apply (equiv A F x).injective
  simp

end

end HodgeConjecture.ResidueFiberReassembly
