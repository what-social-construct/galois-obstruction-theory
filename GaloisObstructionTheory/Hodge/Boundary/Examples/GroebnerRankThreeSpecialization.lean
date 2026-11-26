module

public import GaloisObstructionTheory.Hodge.Boundary.DifferentBaseChange
public import GaloisObstructionTheory.Hodge.Boundary.Examples.GroebnerRankThreeAnnihilator
public import GaloisObstructionTheory.Hodge.Boundary.Examples.GroebnerRankThreeInitial
public import GaloisObstructionTheory.Hodge.Boundary.Examples.RankThreeSquareZero
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Tactic.FinCases

public section

/-!
# Specializing the rank-three Gröbner family

At any field-valued parameter where `t` becomes zero, the base change of the
weighted presentation is the initial algebra. Its different is zero, so
the extended different and the different of the fiber agree.
-/

set_option autoImplicit false

namespace HodgeConjecture.GroebnerRankThree

open Algebra MvPolynomial
open scoped TensorProduct

noncomputable section

variable {R k : Type*} [CommRing R] [Field k] [Algebra R k]

private theorem relationIdeal_map_eq (t : R) (ht : algebraMap R k t = 0) :
    (relationIdeal t).map (MvPolynomial.map (algebraMap R k)) = idealOfVars (Fin 2) k ^ 2 := by
  rw [relationIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  simp only [map_sub, map_pow, map_mul, map_C, map_X, ht, map_zero, zero_mul, sub_zero]
  simp only [pow_two, idealOfVars, Ideal.span_mul_span]
  congr 1
  ext p
  constructor
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨_, ⟨0, rfl⟩, _, ⟨0, rfl⟩, rfl⟩
    · exact ⟨_, ⟨0, rfl⟩, _, ⟨1, rfl⟩, rfl⟩
    · exact ⟨_, ⟨1, rfl⟩, _, ⟨1, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- At `t = 0`, base change of the presented family gives the weight-initial
quotient of the three-point ideal. -/
def specializationEquivInitialFiber (t : R) (ht : algebraMap R k t = 0) :
    k ⊗[R] PresentedFamily t ≃ₐ[k]
      (MvPolynomial (Fin 2) k ⧸ totalDegreeInitialIdeal (threePointIdeal k)) := by
  let e : k ⊗[R] MvPolynomial (Fin 2) R ≃ₐ[k] MvPolynomial (Fin 2) k :=
    MvPolynomial.algebraTensorAlgEquiv R k
  have hcomp : e.toRingHom.comp
      (Algebra.TensorProduct.includeRight : MvPolynomial (Fin 2) R →ₐ[R]
        k ⊗[R] MvPolynomial (Fin 2) R).toRingHom = MvPolynomial.map (algebraMap R k) := by
    apply RingHom.ext
    intro p
    change e ((1 : k) ⊗ₜ[R] p) = MvPolynomial.map (algebraMap R k) p
    simp [e]
  refine (Algebra.TensorProduct.tensorQuotientEquiv k _ k (relationIdeal t)).trans
    (Ideal.quotientEquivAlg _ _ e ?_)
  change totalDegreeInitialIdeal (threePointIdeal k) =
    ((relationIdeal t).map (Algebra.TensorProduct.includeRight : MvPolynomial (Fin 2) R →ₐ[R]
      k ⊗[R] MvPolynomial (Fin 2) R).toRingHom).map e.toRingHom
  rw [Ideal.map_map, hcomp, relationIdeal_map_eq t ht, threePoint_totalDegreeInitialIdeal]

/-- The actual base change identifies with the square-zero closed fiber. -/
def specializationEquivSquareZero (t : R) (ht : algebraMap R k t = 0) :
    k ⊗[R] PresentedFamily t ≃ₐ[k] RankThreeSquareZero.Model k :=
  (specializationEquivInitialFiber t ht).trans (threePointInitialFiberEquivSquareZero k)

private theorem specialization_multiplication_comp (t : R) (ht : algebraMap R k t = 0) :
    let e := specializationEquivSquareZero t ht
    (collisionMultiplication k (RankThreeSquareZero.Model k)).toRingHom.comp
        (Algebra.TensorProduct.congr e e).toRingHom =
      e.toRingHom.comp (collisionMultiplication k (k ⊗[R] PresentedFamily t)).toRingHom := by
  let e := specializationEquivSquareZero t ht
  have he : (collisionMultiplication k (RankThreeSquareZero.Model k)).comp
      (Algebra.TensorProduct.congr e e).toAlgHom =
      e.toAlgHom.comp (collisionMultiplication k (k ⊗[R] PresentedFamily t)) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp [collisionMultiplication]
  exact RingHom.ext fun x => DFunLike.congr_fun he x

/-- The Noether different of the actual base-changed algebra is zero. -/
theorem specialization_noetherDifferent_eq_bot (t : R) (ht : algebraMap R k t = 0) :
    collisionNoetherDifferentIdeal k (k ⊗[R] PresentedFamily t) = ⊥ := by
  let e := specializationEquivSquareZero t ht
  let eTensor := Algebra.TensorProduct.congr e e
  have hd := noetherDifferentIdeal_map_eq_of_equiv eTensor.toRingEquiv e.toRingEquiv
    (collisionMultiplication k (k ⊗[R] PresentedFamily t)).toRingHom
    (collisionMultiplication k (RankThreeSquareZero.Model k)).toRingHom
    (specialization_multiplication_comp t ht)
  change (collisionNoetherDifferentIdeal k (k ⊗[R] PresentedFamily t)).map e.toRingHom =
    collisionNoetherDifferentIdeal k (RankThreeSquareZero.Model k) at hd
  rw [RankThreeSquareZero.noetherDifferent_eq_bot] at hd
  exact (Ideal.map_eq_bot_iff_of_injective e.injective).mp hd

/-- The Noether different commutes with the closed-fiber specialization. -/
theorem specialization_map_noetherDifferent (t : R) (ht : algebraMap R k t = 0) :
    (collisionNoetherDifferentIdeal R (PresentedFamily t)).map
        (Algebra.TensorProduct.includeRight : PresentedFamily t →ₐ[R]
          k ⊗[R] PresentedFamily t).toRingHom =
      collisionNoetherDifferentIdeal k (k ⊗[R] PresentedFamily t) := by
  apply le_antisymm (map_collisionNoetherDifferentIdeal_le R k (PresentedFamily t))
  rw [specialization_noetherDifferent_eq_bot t ht]
  exact bot_le

/-- The canonical specialization of the contact quotient is an isomorphism. -/
@[expose] def specializationContactEquiv (t : R) (ht : algebraMap R k t = 0) :
    k ⊗[R] (PresentedFamily t ⧸ collisionNoetherDifferentIdeal R (PresentedFamily t)) ≃ₐ[k]
      (k ⊗[R] PresentedFamily t) ⧸ collisionNoetherDifferentIdeal k (k ⊗[R] PresentedFamily t) :=
  (Algebra.TensorProduct.tensorQuotientEquiv k (PresentedFamily t) k
    (collisionNoetherDifferentIdeal R (PresentedFamily t))).trans
    (Ideal.quotientEquivAlgOfEq k (specialization_map_noetherDifferent t ht))

theorem specializationContactEquiv_toAlgHom (t : R) (ht : algebraMap R k t = 0) :
    (specializationContactEquiv t ht).toAlgHom =
      collisionContactSpecialization R k (PresentedFamily t) :=
  rfl

/-- The diagonal annihilator strictly grows at the closed fiber. Images
of integral annihilator elements are fixed by the flip, whereas the
closed-fiber tensor `u ⊗ v` is in the annihilator and is moved by it. -/
theorem specialization_map_offDiagonalIdeal_lt [IsDomain R] (t : R) (ht₀ : t ≠ 0)
    (ht : algebraMap R k t = 0) (hsurj : Function.Surjective (algebraMap R k)) :
    (collisionOffDiagonalIdeal R (PresentedFamily t)).map
        (collisionBaseChangeMap R k (PresentedFamily t)).toRingHom <
      collisionOffDiagonalIdeal k (k ⊗[R] PresentedFamily t) := by
  let A := PresentedFamily t
  let T := k ⊗[R] A
  let M := RankThreeSquareZero.Model k
  let e := specializationEquivSquareZero t ht
  let eTensor : CollisionAlgebra k T ≃ₐ[k] CollisionAlgebra k M := Algebra.TensorProduct.congr e e
  let f := collisionBaseChangeMap R k A
  have hf : Function.Surjective f :=
    (collisionBaseChangeEquiv R k A).surjective.comp
      (Algebra.TensorProduct.includeLeft_surjective R (CollisionAlgebra R A) hsurj)
  let g := (eTensor.toAlgHom.restrictScalars R).comp f
  have htmul (a b : A) : g (a ⊗ₜ[R] b) = e (1 ⊗ₜ[R] a) ⊗ₜ[k] e (1 ⊗ₜ[R] b) := by
    change eTensor (collisionBaseChangeEquiv R k A ((a ⊗ₜ[R] b) ⊗ₜ[R] (1 : k))) = _
    rw [collisionBaseChangeEquiv_tmul]
    simp [eTensor]
    rfl
  have hswap : ((Algebra.TensorProduct.comm k M M).toAlgHom.restrictScalars R).comp g =
      g.comp (Algebra.TensorProduct.comm R A A).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro a b
    change Algebra.TensorProduct.comm k M M (g (a ⊗ₜ[R] b)) = g (b ⊗ₜ[R] a)
    simp [htmul]
  have hideal : (collisionOffDiagonalIdeal k T).map eTensor.toRingHom =
      collisionOffDiagonalIdeal k M :=
    map_ker_annihilator_eq_of_equiv eTensor.toRingEquiv e.toRingEquiv
      (collisionMultiplication k T).toRingHom (collisionMultiplication k M).toRingHom
      (specialization_multiplication_comp t ht)
  refine lt_of_le_of_ne (map_collisionOffDiagonalIdeal_le R k A) ?_
  intro h
  obtain ⟨z, hz, hzswap⟩ := RankThreeSquareZero.exists_annihilator_ne_swap k
  rw [← hideal] at hz
  obtain ⟨w, hw, hwe⟩ := (Ideal.mem_map_iff_of_surjective _ eTensor.surjective).mp hz
  rw [← h] at hw
  obtain ⟨z₀, hz₀, hzf⟩ := (Ideal.mem_map_iff_of_surjective _ hf).mp hw
  have hgz : g z₀ = z := (congrArg eTensor hzf).trans hwe
  have hs := DFunLike.congr_fun hswap z₀
  change Algebra.TensorProduct.comm k M M (g z₀) = g (Algebra.TensorProduct.comm R A A z₀) at hs
  rw [annihilator_swap ht₀ z₀ hz₀, hgz] at hs
  exact hzswap hs

end

end HodgeConjecture.GroebnerRankThree
