module

public import GaloisObstructionTheory.Hodge.Boundary.AnnihilatorBaseChange
public import GaloisObstructionTheory.Hodge.Boundary.Different
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public section

/-!
# Base change of diagonal contact

The kernel of a surjective augmentation extends under arbitrary base change.
The resulting specialization map on contact quotients is an isomorphism under
flat base change when the diagonal ideal is finitely generated.
-/

set_option autoImplicit false

namespace HodgeConjecture

open Algebra
open scoped TensorProduct

noncomputable section

variable {B S C A : Type*} [CommRing B] [CommRing S] [CommRing C] [CommRing A]
variable [Algebra B S] [Algebra B C] [Algebra B A]

/-- The base change of a `B`-algebra augmentation along `B → S`. -/
abbrev baseChangedAugmentation (μ : C →ₐ[B] A) : C ⊗[B] S →ₐ[B] A ⊗[B] S :=
  Algebra.TensorProduct.map μ (AlgHom.id B S)

theorem baseChangedAugmentation_ker (μ : C →ₐ[B] A) (hμ : Function.Surjective μ) :
    RingHom.ker (baseChangedAugmentation (S := S) μ).toRingHom =
      (RingHom.ker μ.toRingHom).map (algebraMap C (C ⊗[B] S)) :=
  Algebra.TensorProduct.rTensor_ker μ (C := S) hμ

private theorem baseChangedAugmentation_comp (μ : C →ₐ[B] A) :
    (algebraMap A (A ⊗[B] S)).comp μ.toRingHom =
      (baseChangedAugmentation (S := S) μ).toRingHom.comp (algebraMap C (C ⊗[B] S)) := by
  ext x
  simp [baseChangedAugmentation]

private theorem map_annihilator_le {T : Type*} [CommRing T] (f : C →+* T) (J : Ideal C) :
    J.annihilator.map f ≤ (J.map f).annihilator := by
  apply Submodule.le_annihilator_iff.mpr
  change J.annihilator.map f * J.map f = ⊥
  rw [← Ideal.map_mul, Submodule.annihilator_mul, Ideal.map_bot]

/-- The extended different is contained in the different formed on any fiber. -/
theorem map_noetherDifferentIdeal_le (μ : C →ₐ[B] A) (hμ : Function.Surjective μ) :
    (noetherDifferentIdeal μ.toRingHom).map (algebraMap A (A ⊗[B] S)) ≤
      noetherDifferentIdeal (baseChangedAugmentation (S := S) μ).toRingHom := by
  rw [noetherDifferentIdeal, Ideal.map_map, baseChangedAugmentation_comp, ← Ideal.map_map]
  exact Ideal.map_mono (baseChangedAugmentation_ker (S := S) μ hμ ▸
    map_annihilator_le (algebraMap C (C ⊗[B] S)) (RingHom.ker μ.toRingHom))

/-- With finitely generated diagonal kernel, flat base change preserves the different. -/
theorem map_noetherDifferentIdeal_eq_of_flat [Module.Flat B S]
    (μ : C →ₐ[B] A) (hμ : Function.Surjective μ) (hJ : (RingHom.ker μ.toRingHom).FG) :
    (noetherDifferentIdeal μ.toRingHom).map (algebraMap A (A ⊗[B] S)) =
      noetherDifferentIdeal (baseChangedAugmentation (S := S) μ).toRingHom := by
  rw [noetherDifferentIdeal, Ideal.map_map, baseChangedAugmentation_comp, ← Ideal.map_map,
    map_annihilator_eq_of_flat _ hJ, ← baseChangedAugmentation_ker μ hμ]
  rfl

private theorem map_annihilator_eq_of_equiv {T : Type*} [CommRing T] (e : C ≃+* T)
    (J : Ideal C) : J.annihilator.map e.toRingHom = (J.map e.toRingHom).annihilator := by
  apply le_antisymm (map_annihilator_le e.toRingHom J)
  have hinv : e.symm.toRingHom.comp e.toRingHom = RingHom.id C := by
    ext x
    exact e.symm_apply_apply x
  have h : e.toRingHom.comp e.symm.toRingHom = RingHom.id T := by
    ext x
    exact e.apply_symm_apply x
  simpa only [Ideal.map_map, hinv, h, Ideal.map_id] using
    Ideal.map_mono (f := e.toRingHom)
      (map_annihilator_le e.symm.toRingHom (J.map e.toRingHom))

private theorem map_ker_eq_of_equiv
    {C' A' : Type*} [CommRing C'] [CommRing A'] (e : C ≃+* C') (f : A ≃+* A')
    (μ : C →+* A) (μ' : C' →+* A') (h : μ'.comp e.toRingHom = f.toRingHom.comp μ) :
    (RingHom.ker μ).map e.toRingHom = RingHom.ker μ' := by
  have hker : (RingHom.ker μ').comap e.toRingHom = RingHom.ker μ := by
    rw [RingHom.comap_ker, h, RingHom.ker_comp_of_injective _ f.injective]
  rw [← hker, Ideal.map_comap_of_surjective e.toRingHom e.surjective]

/-- An isomorphism of augmentations transports the annihilator of their kernels. -/
theorem map_ker_annihilator_eq_of_equiv
    {C' A' : Type*} [CommRing C'] [CommRing A'] (e : C ≃+* C') (f : A ≃+* A')
    (μ : C →+* A) (μ' : C' →+* A') (h : μ'.comp e.toRingHom = f.toRingHom.comp μ) :
    (RingHom.ker μ).annihilator.map e.toRingHom = (RingHom.ker μ').annihilator := by
  rw [map_annihilator_eq_of_equiv, map_ker_eq_of_equiv e f μ μ' h]

/-- An isomorphism of augmentations transports their Noether different ideals. -/
theorem noetherDifferentIdeal_map_eq_of_equiv
    {C' A' : Type*} [CommRing C'] [CommRing A'] (e : C ≃+* C') (f : A ≃+* A')
    (μ : C →+* A) (μ' : C' →+* A') (h : μ'.comp e.toRingHom = f.toRingHom.comp μ) :
    (noetherDifferentIdeal μ).map f.toRingHom = noetherDifferentIdeal μ' := by
  rw [noetherDifferentIdeal, Ideal.map_map, ← h, ← Ideal.map_map,
    map_ker_annihilator_eq_of_equiv e f μ μ' h, noetherDifferentIdeal]

section Collision

variable (B S A)

/-- Base change identifies the two constructions of the collision algebra. -/
def collisionBaseChangeEquiv :
    CollisionAlgebra B A ⊗[B] S ≃ₐ[B] CollisionAlgebra S (S ⊗[B] A) :=
  (Algebra.TensorProduct.comm B (CollisionAlgebra B A) S).trans
    (((Algebra.TensorProduct.assoc B B S S A A).symm.trans
        (Algebra.TensorProduct.cancelBaseChange B S S (S ⊗[B] A) A).symm).restrictScalars B)

@[simp]
theorem collisionBaseChangeEquiv_tmul (a b : A) (s : S) :
    collisionBaseChangeEquiv B S A ((a ⊗ₜ[B] b) ⊗ₜ[B] s) =
      (s ⊗ₜ[B] a) ⊗ₜ[S] (1 ⊗ₜ[B] b) := by
  simp [collisionBaseChangeEquiv]

theorem collisionBaseChangeEquiv_intertwines :
    ((collisionMultiplication S (S ⊗[B] A)).restrictScalars B).comp
        (collisionBaseChangeEquiv B S A).toAlgHom =
      (Algebra.TensorProduct.comm B A S).toAlgHom.comp
        (baseChangedAugmentation (S := S) (collisionMultiplication B A)) := by
  ext a <;> simp [baseChangedAugmentation, Algebra.TensorProduct.tmul_mul_tmul]
  change (collisionMultiplication S (S ⊗[B] A))
    (collisionBaseChangeEquiv B S A (((1 : A) ⊗ₜ[B] (1 : A)) ⊗ₜ[B] a)) = a ⊗ₜ[B] 1
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The map of collision algebras induced by change of base. -/
def collisionBaseChangeMap : CollisionAlgebra B A →ₐ[B] CollisionAlgebra S (S ⊗[B] A) :=
  (collisionBaseChangeEquiv B S A).toAlgHom.comp Algebra.TensorProduct.includeLeft

/-- The diagonal ideal commutes with arbitrary base change. -/
theorem map_collisionObstructionIdeal :
    (collisionObstructionIdeal B A).map (collisionBaseChangeMap B S A).toRingHom =
      collisionObstructionIdeal S (S ⊗[B] A) := by
  change (RingHom.ker (collisionMultiplication B A).toRingHom).map
      ((collisionBaseChangeEquiv B S A).toRingEquiv.toRingHom.comp
        (algebraMap (CollisionAlgebra B A) (CollisionAlgebra B A ⊗[B] S))) =
    RingHom.ker (collisionMultiplication S (S ⊗[B] A)).toRingHom
  rw [← Ideal.map_map, ← baseChangedAugmentation_ker _ (collisionMultiplication_surjective B A)]
  exact map_ker_eq_of_equiv (collisionBaseChangeEquiv B S A).toRingEquiv
    (Algebra.TensorProduct.comm B A S).toRingEquiv _ _
    (congrArg AlgHom.toRingHom (collisionBaseChangeEquiv_intertwines B S A))

/-- The extended diagonal annihilator is contained in the new annihilator. -/
theorem map_collisionOffDiagonalIdeal_le :
    (collisionOffDiagonalIdeal B A).map (collisionBaseChangeMap B S A).toRingHom ≤
      collisionOffDiagonalIdeal S (S ⊗[B] A) := by
  unfold collisionOffDiagonalIdeal
  rw [← map_collisionObstructionIdeal B S A]
  exact map_annihilator_le _ _

/-- A flat base map preserves the annihilator of the finitely generated diagonal ideal. -/
theorem map_collisionOffDiagonalIdeal_eq_of_flat [Module.Flat B S]
    (hJ : (collisionObstructionIdeal B A).FG) :
    (collisionOffDiagonalIdeal B A).map (collisionBaseChangeMap B S A).toRingHom =
      collisionOffDiagonalIdeal S (S ⊗[B] A) := by
  let C := CollisionAlgebra B A
  let i := algebraMap C (C ⊗[B] S)
  let e := (collisionBaseChangeEquiv B S A).toRingEquiv
  change ((collisionObstructionIdeal B A).annihilator.map (e.toRingHom.comp i)) = _
  rw [← Ideal.map_map, map_annihilator_eq_of_flat _ hJ, map_annihilator_eq_of_equiv, Ideal.map_map]
  exact congrArg Submodule.annihilator (map_collisionObstructionIdeal B S A)

private theorem collisionNoetherDifferentIdeal_baseChangedAugmentation :
    (noetherDifferentIdeal
      (baseChangedAugmentation (S := S) (collisionMultiplication B A)).toRingHom).map
        (Algebra.TensorProduct.comm B A S).toRingEquiv.toRingHom =
      collisionNoetherDifferentIdeal S (S ⊗[B] A) :=
  noetherDifferentIdeal_map_eq_of_equiv (collisionBaseChangeEquiv B S A).toRingEquiv
    (Algebra.TensorProduct.comm B A S).toRingEquiv _ _
    (congrArg AlgHom.toRingHom (collisionBaseChangeEquiv_intertwines B S A))

/-- Under any base change, the fiber different contains the extended different. -/
theorem map_collisionNoetherDifferentIdeal_le :
    (collisionNoetherDifferentIdeal B A).map
        (Algebra.TensorProduct.includeRight : A →ₐ[B] S ⊗[B] A).toRingHom ≤
      collisionNoetherDifferentIdeal S (S ⊗[B] A) := by
  rw [← collisionNoetherDifferentIdeal_baseChangedAugmentation B S A]
  change (collisionNoetherDifferentIdeal B A).map
    ((Algebra.TensorProduct.comm B A S).toRingEquiv.toRingHom.comp
      (algebraMap A (A ⊗[B] S))) ≤ _
  rw [← Ideal.map_map (algebraMap A (A ⊗[B] S))
    (Algebra.TensorProduct.comm B A S).toRingEquiv.toRingHom]
  exact Ideal.map_mono (map_noetherDifferentIdeal_le (collisionMultiplication B A)
    (S := S) (collisionMultiplication_surjective B A))

/-- The collision Noether different commutes with flat base change. -/
theorem map_collisionNoetherDifferentIdeal_eq_of_flat [Module.Flat B S]
    (hJ : (collisionObstructionIdeal B A).FG) :
    (collisionNoetherDifferentIdeal B A).map
        (Algebra.TensorProduct.includeRight : A →ₐ[B] S ⊗[B] A).toRingHom =
      collisionNoetherDifferentIdeal S (S ⊗[B] A) := by
  rw [← collisionNoetherDifferentIdeal_baseChangedAugmentation B S A]
  change (collisionNoetherDifferentIdeal B A).map
    ((Algebra.TensorProduct.comm B A S).toRingEquiv.toRingHom.comp
      (algebraMap A (A ⊗[B] S))) = _
  rw [← Ideal.map_map (algebraMap A (A ⊗[B] S))
    (Algebra.TensorProduct.comm B A S).toRingEquiv.toRingHom]
  exact congrArg (Ideal.map (Algebra.TensorProduct.comm B A S).toRingEquiv.toRingHom)
    (map_noetherDifferentIdeal_eq_of_flat (collisionMultiplication B A)
      (S := S) (collisionMultiplication_surjective B A) hJ)

/-- Base-changing the contact quotient surjects onto contact formed after base change. -/
def collisionContactSpecialization :
    S ⊗[B] (A ⧸ collisionNoetherDifferentIdeal B A) →ₐ[S]
      (S ⊗[B] A) ⧸ collisionNoetherDifferentIdeal S (S ⊗[B] A) :=
  (Ideal.Quotient.factorₐ S (map_collisionNoetherDifferentIdeal_le B S A)).comp
    (Algebra.TensorProduct.tensorQuotientEquiv S A S (collisionNoetherDifferentIdeal B A)).toAlgHom

theorem collisionContactSpecialization_surjective :
    Function.Surjective (collisionContactSpecialization B S A) :=
  (Ideal.Quotient.factor_surjective (map_collisionNoetherDifferentIdeal_le B S A)).comp
    (Algebra.TensorProduct.tensorQuotientEquiv S A S (collisionNoetherDifferentIdeal B A)).surjective

/-- Contact specializes isomorphically exactly when the two Noether differents agree. -/
theorem collisionContactSpecialization_bijective_iff :
    Function.Bijective (collisionContactSpecialization B S A) ↔
      (collisionNoetherDifferentIdeal B A).map
        (Algebra.TensorProduct.includeRight : A →ₐ[B] S ⊗[B] A).toRingHom =
          collisionNoetherDifferentIdeal S (S ⊗[B] A) := by
  let transport := Algebra.TensorProduct.tensorQuotientEquiv (R := B) S A S
    (collisionNoetherDifferentIdeal B A)
  have inclusion := map_collisionNoetherDifferentIdeal_le B S A
  change Function.Bijective ((Ideal.Quotient.factor inclusion) ∘ transport) ↔ _
  refine (Function.Bijective.of_comp_iff (Ideal.Quotient.factor inclusion) transport.bijective).trans ?_
  constructor
  · intro h
    refine le_antisymm inclusion fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp (h.injective ?_)
    rw [map_zero, Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  · intro h
    exact (Ideal.quotientEquivAlgOfEq S h).bijective

/-- For a flat base map, forming the contact quotient commutes with base change. -/
def collisionContactBaseChangeEquiv [Module.Flat B S] (hJ : (collisionObstructionIdeal B A).FG) :
    S ⊗[B] (A ⧸ collisionNoetherDifferentIdeal B A) ≃ₐ[S]
      (S ⊗[B] A) ⧸ collisionNoetherDifferentIdeal S (S ⊗[B] A) :=
  (Algebra.TensorProduct.tensorQuotientEquiv S A S (collisionNoetherDifferentIdeal B A)).trans
    (Ideal.quotientEquivAlgOfEq S (map_collisionNoetherDifferentIdeal_eq_of_flat B S A hJ))

theorem collisionContactBaseChangeEquiv_toAlgHom [Module.Flat B S]
    (hJ : (collisionObstructionIdeal B A).FG) :
    (collisionContactBaseChangeEquiv B S A hJ).toAlgHom = collisionContactSpecialization B S A :=
  rfl

end Collision

end

end HodgeConjecture
