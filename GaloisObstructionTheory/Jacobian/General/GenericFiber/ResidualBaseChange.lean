module

public import GaloisObstructionTheory.Jacobian.General.GenericFiber.CollisionDiagonal
public import GaloisObstructionTheory.Jacobian.General.ResidualCollision.Algebra
public import GaloisObstructionTheory.Hodge.Boundary.DifferentBaseChange
public import Mathlib.RingTheory.Finiteness.Ideal

public section

/-! # The affine first-colon residual at the generic point -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

namespace CollisionIdeals

open scoped TensorProduct

noncomputable section

universe u v w

section Flat

variable {B K C A Q D E : Type*}
variable [CommRing B] [CommRing K] [CommRing C] [CommRing A] [CommRing Q]
variable [CommRing D] [CommRing E] [Algebra B K] [Algebra B C] [Algebra B A] [Algebra B Q]
variable [Algebra K D] [Algebra K E] [Module.Flat B K]

/-- Base change of a residual quotient, transported to a compatible presentation. -/
private def baseChangeResidualEquiv
    (μ : C →ₐ[B] A) (q : C →ₐ[B] Q)
    (hμ : Function.Surjective μ) (hq : Function.Surjective q)
    (hAnn : RingHom.ker q.toRingHom = (RingHom.ker μ.toRingHom).annihilator)
    (hJ : (RingHom.ker μ.toRingHom).FG)
    (e : K ⊗[B] C ≃ₐ[K] D) (f : K ⊗[B] A ≃ₐ[K] E) (δ : D →ₐ[K] E)
    (hdiag : δ.comp e.toAlgHom = f.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K K) μ)) :
    K ⊗[B] Q ≃ₐ[K] (D ⧸ (RingHom.ker δ.toRingHom).annihilator) := by
  let qK := Algebra.TensorProduct.map (AlgHom.id K K) q
  let μK := Algebra.TensorProduct.map (AlgHom.id K K) μ
  let i : C →ₐ[B] K ⊗[B] C := Algebra.TensorProduct.includeRight
  letI : Algebra C (K ⊗[B] C) := Algebra.TensorProduct.rightAlgebra
  letI : Module.Flat C (K ⊗[B] C) :=
    Module.Flat.of_linearEquiv (Algebra.TensorProduct.commRight B C K).symm.toLinearEquiv
  have hker : RingHom.ker qK.toRingHom = (RingHom.ker μK.toRingHom).annihilator := by
    rw [show RingHom.ker qK.toRingHom = (RingHom.ker q.toRingHom).map i.toRingHom from
      Algebra.TensorProduct.lTensor_ker q hq,
      show RingHom.ker μK.toRingHom = (RingHom.ker μ.toRingHom).map i.toRingHom from
        Algebra.TensorProduct.lTensor_ker μ hμ, hAnn]
    exact HodgeConjecture.map_annihilator_eq_of_flat _ hJ
  let qD := qK.comp e.symm.toAlgHom
  have hqD : Function.Surjective qD :=
    (Algebra.TensorProduct.map_surjective (AlgHom.id K K) q
      (fun k => ⟨k, rfl⟩) hq).comp e.symm.surjective
  have hqDKer : RingHom.ker qD.toRingHom = (RingHom.ker δ.toRingHom).annihilator := by
    change RingHom.ker (qK.toRingHom.comp e.symm.toRingEquiv.toRingHom) = _
    rw [← RingHom.comap_ker]
    change (RingHom.ker qK.toRingHom).comap e.toRingEquiv.symm = _
    rw [← Ideal.map_comap_of_equiv e.toRingEquiv, hker]
    exact HodgeConjecture.map_ker_annihilator_eq_of_equiv e.toRingEquiv f.toRingEquiv _ _
      (congrArg AlgHom.toRingHom hdiag)
  exact (Ideal.quotientKerAlgEquivOfSurjective hqD).symm.trans (Ideal.quotientEquivAlgOfEq K hqDKer)

end Flat

variable {R : Type u} [CommRing R] {ι κ : Type v}

/-- The first-colon quotient kills precisely the annihilator of the diagonal ideal. -/
theorem collisionToOffDiagonal_ker (F : κ → SourceRing R ι) :
    RingHom.ker (collisionToOffDiagonal F).toRingHom = (obstructionIdeal F).annihilator := by
  let q := Ideal.Quotient.mk (collisionIdeal F)
  apply Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
  rw [RingHom.comap_ker]
  change RingHom.ker (Ideal.Quotient.mk (collisionOffDiagonalIdeal F)) =
    (obstructionIdeal F).annihilator.comap q
  rw [Ideal.mk_ker]
  exact (comap_annihilator_map_quotient_eq_colon (collisionIdeal F) _).symm

private theorem polynomialDiagonalIdeal_fg [Finite ι] (F : κ → SourceRing R ι) :
    (obstructionIdeal F).FG :=
  Ideal.FG.map (Submodule.fg_span (R := PairRing R ι)
    (Set.finite_range (diagonalGenerator (R := R) (ι := ι)))) _

variable [IsDomain R] [Finite ι]

/-- The coordinate image algebra acts on the first-colon quotient through the collision ring. -/
@[expose, instance_reducible]
def polynomialImageOffDiagonalAlgebra (F : κ → SourceRing R ι) :
    Algebra (polynomialMapImageAlgebra F) (OffDiagonalRing F) :=
  letI := polynomialImageCollisionAlgebra F
  ((collisionToOffDiagonal F).toRingHom.comp
    (algebraMap (polynomialMapImageAlgebra F) (CollisionRing F))).toAlgebra

attribute [local instance] polynomialImageCollisionAlgebra polynomialImageOffDiagonalAlgebra

variable (F : κ → SourceRing R ι)

local notation "Base" => polynomialMapImageAlgebra F
local notation "BaseField" => PolynomialBaseFunctionField F
local notation "SourceField" => PolynomialSourceFunctionField (R := R) (ι := ι)

variable (hsurj : Function.Surjective (polynomialGenericSourceTensorMap F))

private def polynomialGenericOffDiagonalEquivOfDiagonal
    {D : Type*} [CommRing D] [Algebra BaseField D]
    (e : BaseField ⊗[Base] CollisionRing F ≃ₐ[BaseField] D)
    (δ : D →ₐ[BaseField] SourceField)
    (hdiag : δ.comp e.toAlgHom = polynomialGenericCollisionDiagonal F hsurj) :
    BaseField ⊗[Base] OffDiagonalRing F ≃ₐ[BaseField] (D ⧸ (RingHom.ker δ.toRingHom).annihilator) := by
  let q : CollisionRing F →ₐ[Base] OffDiagonalRing F :=
    { toRingHom := (collisionToOffDiagonal F).toRingHom, commutes' := fun _ => rfl }
  have hq : Function.Surjective q :=
    Ideal.Quotient.factor_surjective (collisionIdeal_le_collisionOffDiagonalIdeal F)
  let μ := polynomialImageCollisionDiagonal F
  have hμKer : RingHom.ker μ.toRingHom = obstructionIdeal F := collisionDiagonal_ker F
  letI : Module.Flat Base BaseField := IsLocalization.flat BaseField (nonZeroDivisors Base)
  exact baseChangeResidualEquiv μ q (collisionDiagonal_surjective F) hq
    (hμKer ▸ collisionToOffDiagonal_ker F) (hμKer ▸ polynomialDiagonalIdeal_fg F)
    e (polynomialGenericSourceEquiv F hsurj) δ hdiag

/-- The generic fiber of the affine residual is the intrinsic residual of the field extension. -/
def polynomialGenericOffDiagonalEquivIntrinsicResidual :
    BaseField ⊗[Base] OffDiagonalRing F ≃ₐ[BaseField]
      ((SourceField ⊗[BaseField] SourceField) ⧸ (RingHom.ker
        (diagonalMultiplication (B := BaseField) (A := SourceField)).toRingHom).annihilator) := by
  let e := polynomialGenericCollisionEquiv F hsurj
  have hcompat := polynomialGenericCollisionEquiv_intertwines_diagonal F hsurj
  rw [primitiveTensorDiagonal_restrictScalars BaseField SourceField] at hcompat
  exact polynomialGenericOffDiagonalEquivOfDiagonal F hsurj e _ hcompat

/-- A compatible generic product identifies the localized first-colon quotient with its second factor. -/
def polynomialGenericOffDiagonalEquivOfProduct
    (N : Type w) [CommRing N] [Algebra BaseField N]
    (e : BaseField ⊗[Base] CollisionRing F ≃ₐ[BaseField] (SourceField × N))
    (hdiag : (AlgHom.fst BaseField SourceField N).comp e.toAlgHom =
      polynomialGenericCollisionDiagonal F hsurj) :
    BaseField ⊗[Base] OffDiagonalRing F ≃ₐ[BaseField] N := by
  let π := AlgHom.snd BaseField SourceField N
  have hsnd : Function.Surjective π := fun n => ⟨(0, n), rfl⟩
  have he : (RingHom.ker (AlgHom.fst BaseField SourceField N).toRingHom).annihilator =
      RingHom.ker π.toRingHom :=
    annihilator_diagonalKernel_eq_residualKernel (AlgEquiv.refl :
      (SourceField × N) ≃ₐ[BaseField] (SourceField × N))
  exact (polynomialGenericOffDiagonalEquivOfDiagonal F hsurj e _ hdiag).trans
    ((Ideal.quotientEquivAlgOfEq BaseField he).trans (Ideal.quotientKerAlgEquivOfSurjective hsnd))

end

end CollisionIdeals
