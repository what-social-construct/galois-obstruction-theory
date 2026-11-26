module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

/-!
# Invariants of scalar extension

A tensor fixed by all automorphisms of a finite Galois extension descends
to the original algebra. In a basis extended from the base field, this
amounts to descent of each of its finitely many nonzero coefficients.
-/

set_option autoImplicit false

namespace CollisionIdeals

open scoped TensorProduct

variable {K N A : Type*}
  [Field K] [Field N] [CommRing A] [Algebra K N] [Algebra K A]

private theorem baseChange_repr_map
    {ι : Type*} (b : Module.Basis ι K A) (f : N →ₐ[K] N) (z : N ⊗[K] A) (i : ι) :
    (b.baseChange N).repr (Algebra.TensorProduct.map f (AlgHom.id K A) z) i =
      f ((b.baseChange N).repr z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul x a => simp [Algebra.smul_def]
  | add z w hz hw => simp [hz, hw]

/-- The tensors fixed under the action on the first factor are exactly the
image of `a ↦ 1 ⊗ₜ a`. -/
theorem mem_range_includeRight_iff_fixed
    [FiniteDimensional K N] [IsGalois K N] (z : N ⊗[K] A) :
    z ∈ Set.range (Algebra.TensorProduct.includeRight : A →ₐ[K] N ⊗[K] A) ↔
      ∀ g : N ≃ₐ[K] N, Algebra.TensorProduct.map g.toAlgHom (AlgHom.id K A) z = z := by
  constructor
  · rintro ⟨a, rfl⟩ g
    simp
  · intro hz
    classical
    let b := Module.Free.chooseBasis K A
    let coefficient := (b.baseChange N).repr z
    have coefficient_in_range (i : Module.Free.ChooseBasisIndex K A) :
        coefficient i ∈ Set.range (algebraMap K N) := by
      apply (IsGalois.mem_range_algebraMap_iff_fixed (coefficient i)).2
      intro g
      have map_coefficient := baseChange_repr_map b g.toAlgHom z i
      rw [hz g] at map_coefficient
      exact map_coefficient.symm
    let liftCoefficient := Function.invFun (algebraMap K N)
    have lift_zero : liftCoefficient 0 = 0 := by
      simpa [liftCoefficient] using
        Function.leftInverse_invFun (RingHom.injective (algebraMap K N)) (0 : K)
    let lifted := Finsupp.mapRange liftCoefficient lift_zero coefficient
    refine ⟨b.repr.symm lifted, (b.baseChange N).repr.injective ?_⟩
    ext i
    simp only [Algebra.TensorProduct.includeRight_apply, Module.Basis.baseChange_repr_tmul,
      LinearEquiv.apply_symm_apply, Algebra.smul_def, mul_one]
    exact Function.invFun_eq (coefficient_in_range i)

end CollisionIdeals
