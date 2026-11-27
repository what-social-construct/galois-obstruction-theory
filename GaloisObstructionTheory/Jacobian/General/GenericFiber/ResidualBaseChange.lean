module

public import GaloisObstructionTheory.Jacobian.General.GenericFiber.CollisionDiagonal
public import GaloisObstructionTheory.Jacobian.General.ResidualCollision.Algebra
public import GaloisObstructionTheory.Hodge.Boundary.DifferentBaseChange
public import Mathlib.RingTheory.Finiteness.Ideal

public section

/-!
# The affine first-colon residual at the generic point

The quotient map over the coordinate image base gives the generic residual
map. Its kernel is the annihilator of the generic diagonal kernel by flat
base change for finitely generated diagonal ideals, or directly by
complementary idempotents when the affine diagonal is clopen.
-/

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

private theorem baseChangeResidual_ker
    (μ : C →ₐ[B] A) (q : C →ₐ[B] Q)
    (hμ : Function.Surjective μ) (hq : Function.Surjective q)
    (hAnn : RingHom.ker q.toRingHom = (RingHom.ker μ.toRingHom).annihilator)
    (hJ : (RingHom.ker μ.toRingHom).FG) :
    RingHom.ker (Algebra.TensorProduct.map (AlgHom.id K K) q).toRingHom =
      (RingHom.ker (Algebra.TensorProduct.map (AlgHom.id K K) μ).toRingHom).annihilator := by
  let qK := Algebra.TensorProduct.map (AlgHom.id K K) q
  let μK := Algebra.TensorProduct.map (AlgHom.id K K) μ
  let i : C →ₐ[B] K ⊗[B] C := Algebra.TensorProduct.includeRight
  let : Algebra C (K ⊗[B] C) := Algebra.TensorProduct.rightAlgebra
  let : Module.Flat C (K ⊗[B] C) :=
    Module.Flat.of_linearEquiv (Algebra.TensorProduct.commRight B C K).symm.toLinearEquiv
  change RingHom.ker qK.toRingHom = (RingHom.ker μK.toRingHom).annihilator
  rw [show RingHom.ker qK.toRingHom = (RingHom.ker q.toRingHom).map i.toRingHom from
    Algebra.TensorProduct.lTensor_ker q hq,
    show RingHom.ker μK.toRingHom = (RingHom.ker μ.toRingHom).map i.toRingHom from
      Algebra.TensorProduct.lTensor_ker μ hμ, hAnn]
  exact HodgeConjecture.map_annihilator_eq_of_flat _ hJ

omit [Module.Flat B K] in
private theorem baseChangeResidual_ker_of_idempotent
    (μ : C →ₐ[B] A) (q : C →ₐ[B] Q)
    (hμ : Function.Surjective μ) (hq : Function.Surjective q)
    (p : C) (hp : IsIdempotentElem p)
    (hμKer : RingHom.ker μ.toRingHom = Ideal.span {p})
    (hqKer : RingHom.ker q.toRingHom = Ideal.span {1 - p}) :
    RingHom.ker (Algebra.TensorProduct.map (AlgHom.id K K) q).toRingHom =
      (RingHom.ker (Algebra.TensorProduct.map (AlgHom.id K K) μ).toRingHom).annihilator := by
  let i : C →ₐ[B] K ⊗[B] C := Algebra.TensorProduct.includeRight
  rw [show RingHom.ker (Algebra.TensorProduct.map (AlgHom.id K K) q).toRingHom =
      (RingHom.ker q.toRingHom).map i.toRingHom from Algebra.TensorProduct.lTensor_ker q hq,
    show RingHom.ker (Algebra.TensorProduct.map (AlgHom.id K K) μ).toRingHom =
      (RingHom.ker μ.toRingHom).map i.toRingHom from Algebra.TensorProduct.lTensor_ker μ hμ,
    hμKer, hqKer, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
  change Ideal.span {i (1 - p)} = (Ideal.span {i p}).annihilator
  rw [map_sub i, map_one i]
  exact (annihilator_span_idempotent (A := K ⊗[B] C) (q := i p) (hp.map i)).symm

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
  have hker := baseChangeResidual_ker (K := K) μ q hμ hq hAnn hJ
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

private theorem baseChangeResidualEquiv_apply
    (μ : C →ₐ[B] A) (q : C →ₐ[B] Q)
    (hμ : Function.Surjective μ) (hq : Function.Surjective q)
    (hAnn : RingHom.ker q.toRingHom = (RingHom.ker μ.toRingHom).annihilator)
    (hJ : (RingHom.ker μ.toRingHom).FG)
    (e : K ⊗[B] C ≃ₐ[K] D) (f : K ⊗[B] A ≃ₐ[K] E) (δ : D →ₐ[K] E)
    (hdiag : δ.comp e.toAlgHom = f.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K K) μ)) (x : K ⊗[B] C) :
    baseChangeResidualEquiv μ q hμ hq hAnn hJ e f δ hdiag
      (Algebra.TensorProduct.map (AlgHom.id K K) q x) = Ideal.Quotient.mk _ (e x) := by
  let qK := Algebra.TensorProduct.map (AlgHom.id K K) q
  have hx : (qK.comp e.symm.toAlgHom) (e x) = qK x := by simp
  have hqD : Function.Surjective (qK.comp e.symm.toAlgHom) :=
    (Algebra.TensorProduct.map_surjective (AlgHom.id K K) q
      Function.surjective_id hq).comp e.symm.surjective
  change baseChangeResidualEquiv μ q hμ hq hAnn hJ e f δ hdiag (qK x) = _
  rw [← hx]
  simp only [baseChangeResidualEquiv, AlgEquiv.trans_apply]
  rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply hqD (e x)]
  exact Ideal.quotientEquivAlgOfEq_mk K _ (e x)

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

/-- The residual projection kills the complementary affine idempotent summand. -/
theorem collisionToOffDiagonal_ker_eq_span_complement
    (F : κ → SourceRing R ι) (q : CollisionRing F)
    (hq : IsCollisionOffDiagonalProjector F q) :
    RingHom.ker (collisionToOffDiagonal F).toRingHom = Ideal.span {1 - q} := by
  rw [collisionToOffDiagonal_ker, hq.2]
  exact annihilator_span_idempotent hq.1

private theorem polynomialDiagonalIdeal_fg [Finite ι] (F : κ → SourceRing R ι) :
    (obstructionIdeal F).FG :=
  Ideal.FG.map (Submodule.fg_span (R := PairRing R ι)
    (Set.finite_range (diagonalGenerator (R := R) (ι := ι)))) _

variable [IsDomain R]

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

/-- The affine first-colon quotient map over the coordinate image algebra. -/
@[expose]
def polynomialImageCollisionToOffDiagonal : CollisionRing F →ₐ[Base] OffDiagonalRing F :=
  { toRingHom := (collisionToOffDiagonal F).toRingHom, commutes' := fun _ => rfl }

omit [IsDomain R] in
theorem polynomialImageCollisionToOffDiagonal_surjective :
    Function.Surjective (polynomialImageCollisionToOffDiagonal F) :=
  Ideal.Quotient.factor_surjective (collisionIdeal_le_collisionOffDiagonalIdeal F)

/-- Base change of the affine first-colon quotient map to the target function field. -/
@[expose]
def polynomialGenericCollisionToOffDiagonal :
    (BaseField ⊗[Base] CollisionRing F) →ₐ[BaseField] (BaseField ⊗[Base] OffDiagonalRing F) :=
  Algebra.TensorProduct.map (AlgHom.id BaseField BaseField) (polynomialImageCollisionToOffDiagonal F)

omit [IsDomain R] in
/-- The base-changed residual quotient map is surjective. -/
theorem polynomialGenericCollisionToOffDiagonal_surjective :
    Function.Surjective (polynomialGenericCollisionToOffDiagonal F) :=
  Algebra.TensorProduct.map_surjective _ _ Function.surjective_id
    (polynomialImageCollisionToOffDiagonal_surjective F)

omit [IsDomain R] in
/-- For a clopen affine diagonal the two complementary generators pass to
the generic fiber, identifying the kernel of the residual map. -/
theorem polynomialGenericCollisionToOffDiagonal_ker_eq_annihilator
    (q : CollisionRing F) (hq : IsCollisionOffDiagonalProjector F q) :
    RingHom.ker (polynomialGenericCollisionToOffDiagonal F).toRingHom =
      (RingHom.ker (Algebra.TensorProduct.map (AlgHom.id BaseField BaseField)
        (polynomialImageCollisionDiagonal F)).toRingHom).annihilator := by
  have hμKer : RingHom.ker (polynomialImageCollisionDiagonal F).toRingHom =
      Ideal.span {q} := (collisionDiagonal_ker F).trans hq.2
  exact baseChangeResidual_ker_of_idempotent (K := BaseField)
    (polynomialImageCollisionDiagonal F) (polynomialImageCollisionToOffDiagonal F)
    (collisionDiagonal_surjective F) (polynomialImageCollisionToOffDiagonal_surjective F)
    q hq.1 hμKer (collisionToOffDiagonal_ker_eq_span_complement F q hq)

variable [Finite ι]

omit [IsDomain R] in
/-- For finitely many source coordinates, flat base change identifies the
kernel of the residual map with the annihilator of the generic diagonal. -/
theorem polynomialGenericCollisionToOffDiagonal_ker_eq_annihilator_of_finite :
    RingHom.ker (polynomialGenericCollisionToOffDiagonal F).toRingHom =
      (RingHom.ker (Algebra.TensorProduct.map (AlgHom.id BaseField BaseField)
        (polynomialImageCollisionDiagonal F)).toRingHom).annihilator := by
  have hμKer : RingHom.ker (polynomialImageCollisionDiagonal F).toRingHom =
      obstructionIdeal F := collisionDiagonal_ker F
  let : Module.Flat Base BaseField := IsLocalization.flat BaseField (nonZeroDivisors Base)
  exact baseChangeResidual_ker (polynomialImageCollisionDiagonal F)
    (polynomialImageCollisionToOffDiagonal F) (collisionDiagonal_surjective F)
    (polynomialImageCollisionToOffDiagonal_surjective F)
    (hμKer ▸ collisionToOffDiagonal_ker F) (hμKer ▸ polynomialDiagonalIdeal_fg F)

variable (hsurj : Function.Surjective (polynomialGenericSourceTensorMap F))

private def polynomialGenericOffDiagonalEquivOfDiagonal
    {D : Type*} [CommRing D] [Algebra BaseField D]
    (e : BaseField ⊗[Base] CollisionRing F ≃ₐ[BaseField] D)
    (δ : D →ₐ[BaseField] SourceField)
    (hdiag : δ.comp e.toAlgHom = polynomialGenericCollisionDiagonal F hsurj) :
    BaseField ⊗[Base] OffDiagonalRing F ≃ₐ[BaseField] (D ⧸ (RingHom.ker δ.toRingHom).annihilator) := by
  let μ := polynomialImageCollisionDiagonal F
  have hμKer : RingHom.ker μ.toRingHom = obstructionIdeal F := collisionDiagonal_ker F
  letI : Module.Flat Base BaseField := IsLocalization.flat BaseField (nonZeroDivisors Base)
  exact baseChangeResidualEquiv μ (polynomialImageCollisionToOffDiagonal F)
    (collisionDiagonal_surjective F) (polynomialImageCollisionToOffDiagonal_surjective F)
    (hμKer ▸ collisionToOffDiagonal_ker F) (hμKer ▸ polynomialDiagonalIdeal_fg F)
    e (polynomialGenericSourceEquiv F hsurj) δ hdiag

private theorem polynomialGenericOffDiagonalEquivOfDiagonal_apply
    {D : Type*} [CommRing D] [Algebra BaseField D]
    (e : BaseField ⊗[Base] CollisionRing F ≃ₐ[BaseField] D)
    (δ : D →ₐ[BaseField] SourceField)
    (hdiag : δ.comp e.toAlgHom = polynomialGenericCollisionDiagonal F hsurj)
    (x : BaseField ⊗[Base] CollisionRing F) :
    polynomialGenericOffDiagonalEquivOfDiagonal F hsurj e δ hdiag
      (polynomialGenericCollisionToOffDiagonal F x) = Ideal.Quotient.mk _ (e x) := by
  unfold polynomialGenericOffDiagonalEquivOfDiagonal
  exact baseChangeResidualEquiv_apply _ _ _ _ _ _ e _ δ _ x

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

/-- In a compatible generic product, the localized affine quotient map
becomes the second projection. -/
theorem polynomialGenericOffDiagonalEquivOfProduct_apply
    (N : Type w) [CommRing N] [Algebra BaseField N]
    (e : BaseField ⊗[Base] CollisionRing F ≃ₐ[BaseField] (SourceField × N))
    (hdiag : (AlgHom.fst BaseField SourceField N).comp e.toAlgHom =
      polynomialGenericCollisionDiagonal F hsurj)
    (x : BaseField ⊗[Base] CollisionRing F) :
    polynomialGenericOffDiagonalEquivOfProduct F hsurj N e hdiag
      (polynomialGenericCollisionToOffDiagonal F x) = (e x).2 := by
  simp only [polynomialGenericOffDiagonalEquivOfProduct, AlgEquiv.trans_apply,
    polynomialGenericOffDiagonalEquivOfDiagonal_apply, Ideal.quotientEquivAlgOfEq_mk]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk
    (f := AlgHom.snd BaseField SourceField N) (fun n => ⟨(0, n), rfl⟩) (e x)

end

end CollisionIdeals
