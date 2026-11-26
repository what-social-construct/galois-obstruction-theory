module

public import GaloisObstructionTheory.Jacobian.General.Automorphism.Criteria
public import GaloisObstructionTheory.Jacobian.General.GenericFiber.FunctionField
public import GaloisObstructionTheory.Jacobian.General.Keller.SourceIntersection
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

@[expose] public section

/-!
# Birational Keller maps are polynomial automorphisms

The existing source-intersection theorem says `A ∩ K = B`. When the
function-field extension is trivial, every polynomial source element
belongs to the embedded base field, hence already to the coordinate-image
algebra. Thus substitution is surjective; Keller injectivity gives the
polynomial automorphism. No Ax--Grothendieck or Galois-rigidity input is used.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

open scoped TensorProduct

universe u

variable {k : Type u} [Field k] {n : ℕ}

/-- A Keller map inducing a trivial function-field extension is a
polynomial automorphism, by the existing source/base-field intersection. -/
theorem isPolynomialAutomorphism_of_isKeller_of_functionFieldExtensionTrivial
    (F : PolynomialSelfMap k n) (hKeller : IsKeller F)
    (hTrivial : PolynomialFunctionFieldExtensionTrivial F) :
    IsPolynomialAutomorphism F := by
  have hSurjective : Function.Surjective (coordinateAlgHom F) := by
    intro a
    have hBase :
        algebraMap (SourceRing k (Fin n)) (PolynomialMapSourceFunctionField F) a ∈
          Set.range (algebraMap (PolynomialMapBaseFunctionField F)
            (PolynomialMapSourceFunctionField F)) := by
      exact hTrivial (algebraMap (SourceRing k (Fin n))
        (PolynomialMapSourceFunctionField F) a)
    exact (polynomialSource_mem_range_baseField_iff_of_isKeller F hKeller a).mp hBase
  have hBijective : Function.Bijective (coordinateAlgHom F) :=
    ⟨coordinateAlgHom_injective_of_isKeller F hKeller, hSurjective⟩
  simpa only [IsPolynomialAutomorphism, coordinateAlgHom, MvPolynomial.aeval_eq_bind₁]
    using hBijective

/-- The collision obstruction of a Keller map vanishes exactly when its
coordinate substitution is a polynomial automorphism. -/
theorem obstructionIdeal_eq_bot_iff_isPolynomialAutomorphism_of_isKeller
    (F : PolynomialSelfMap k n) (hKeller : IsKeller F) :
    obstructionIdeal F = ⊥ ↔ IsPolynomialAutomorphism F := by
  refine ⟨?_, obstructionIdeal_eq_bot_of_isPolynomialAutomorphism⟩
  intro hObstruction
  let B := PolynomialImageAlgebra F
  let A := SourceRing k (Fin n)
  let K := PolynomialMapBaseFunctionField F
  let L := PolynomialMapSourceFunctionField F
  let C := CollisionRing F
  let : Algebra B C := polynomialImageCollisionAlgebra F
  let : FiniteDimensional K L := polynomialSourceFunctionField_finiteDimensional_of_isKeller
    F hKeller
  have hPositive : 0 < Module.finrank K L := Module.finrank_pos
  have hSurjective := polynomialGenericSourceTensorMap_surjective_of_finrank_pos F hPositive
  have hDiagonal : Function.Bijective (polynomialImageCollisionDiagonal F) := by
    change Function.Bijective (collisionDiagonal F)
    exact ⟨(collisionDiagonal_injective_iff F).mpr
      ((obstructionIdeal_eq_bot_iff F).mp hObstruction), collisionDiagonal_surjective F⟩
  let diagonal : C ≃ₐ[B] A := AlgEquiv.ofBijective (polynomialImageCollisionDiagonal F) hDiagonal
  let genericDiagonal : L ⊗[K] L ≃ₐ[K] L :=
    (polynomialGenericCollisionEquiv F hSurjective).symm.trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) diagonal).trans
        (polynomialGenericSourceEquiv F hSurjective))
  have hDegree : Module.finrank K L * Module.finrank K L = Module.finrank K L := by
    simpa only [Module.finrank_tensorProduct] using genericDiagonal.toLinearEquiv.finrank_eq
  have hDegreeOne : Module.finrank K L = 1 :=
    Nat.mul_right_cancel hPositive (by simpa only [one_mul] using hDegree)
  exact isPolynomialAutomorphism_of_isKeller_of_functionFieldExtensionTrivial F hKeller
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hDegreeOne).surjective

end

end CollisionIdeals
