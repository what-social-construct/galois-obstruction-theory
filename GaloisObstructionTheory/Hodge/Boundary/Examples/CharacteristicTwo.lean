module

public import GaloisObstructionTheory.Hodge.Boundary.Different
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Contact in a characteristic-two quadratic model

For `A = k[t][x] / (x² + tx + t)`, the collision algebra is an `A`-algebra
on the second root `y`. In characteristic two its relation factors as
`(y - x)(y - x + t)`. The diagonal ideal and its annihilator are generated
by these respective factors. The contact quotient is the doubled special
fiber `k[x] / (x²)`.
-/

set_option autoImplicit false

noncomputable section

open Algebra Polynomial
open scoped Polynomial TensorProduct

namespace HodgeConjecture.CharacteristicTwo

variable (k : Type*) [CommRing k]

/-- The equation `x² + tx + t`, with `t` the base variable. -/
def basePoly : k[X][X] := X ^ 2 + C (X : k[X]) * X + C (X : k[X])

abbrev Model := AdjoinRoot (basePoly k)

/-- The base parameter in the model. -/
def parameter : Model k := AdjoinRoot.of (basePoly k) X

/-- The marked root of the model equation. -/
def root : Model k := AdjoinRoot.root (basePoly k)

abbrev Collision := CollisionAlgebra k[X] (Model k)

/-- The equation for the second root over the first factor. -/
def collisionPoly : (Model k)[X] :=
  (basePoly k).map (AdjoinRoot.of (basePoly k))

def tensorPoly : (Model k ⊗[k[X]] k[X])[X] :=
  (basePoly k).map (Algebra.TensorProduct.includeRight :
    k[X] →ₐ[k[X]] Model k ⊗[k[X]] k[X]).toRingHom

theorem map_includeRight_eq_tensorPoly :
    (basePoly k).map (Algebra.TensorProduct.includeRight :
      k[X] →ₐ[k[X]] Model k ⊗[k[X]] k[X]).toRingHom = tensorPoly k := rfl

def tensorCoeffs : Model k ⊗[k[X]] k[X] ≃ₐ[Model k] Model k :=
  Algebra.TensorProduct.rid k[X] (Model k) (Model k)

theorem tensorPoly_map :
    (tensorPoly k).map (tensorCoeffs k).toRingHom = collisionPoly k := by
  rw [tensorPoly, collisionPoly, Polynomial.map_map]
  apply congrArg ((basePoly k).map)
  apply RingHom.ext
  intro b
  change (tensorCoeffs k) (1 ⊗ₜ[k[X]] b) = AdjoinRoot.of (basePoly k) b
  simp [tensorCoeffs, Algebra.TensorProduct.rid_tmul, Algebra.smul_def,
    AdjoinRoot.algebraMap_eq]

/-- The actual tensor-product collision algebra with the second root adjoined. -/
def collisionEquiv : Collision k ≃ₐ[Model k] AdjoinRoot (collisionPoly k) :=
  (AdjoinRoot.tensorAlgEquiv (basePoly k) (tensorPoly k) (map_includeRight_eq_tensorPoly k)).trans
    (AdjoinRoot.mapAlgEquiv (tensorCoeffs k) (tensorPoly k) (collisionPoly k)
      (Associated.of_eq (tensorPoly_map k)))

@[simp] theorem collisionEquiv_second_root :
    collisionEquiv k (1 ⊗ₜ[k[X]] root k) = AdjoinRoot.root (collisionPoly k) := by
  rw [collisionEquiv, AlgEquiv.trans_apply, root, AdjoinRoot.tensorAlgEquiv_root,
    AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]

/-- The quotient presentation map to the tensor-product algebra. -/
def presentationMap : (Model k)[X] →+* Collision k :=
  (collisionEquiv k).symm.toRingHom.comp (AdjoinRoot.mk (collisionPoly k))

theorem presentationMap_surjective : Function.Surjective (presentationMap k) :=
  (collisionEquiv k).symm.surjective.comp AdjoinRoot.mk_surjective

@[simp] theorem presentationMap_eq_zero (p : (Model k)[X]) :
    presentationMap k p = 0 ↔ collisionPoly k ∣ p := by
  change (collisionEquiv k).symm (AdjoinRoot.mk (collisionPoly k) p) = 0 ↔ _
  rw [← map_zero (collisionEquiv k).symm, (collisionEquiv k).symm.injective.eq_iff,
    AdjoinRoot.mk_eq_zero]

@[simp] theorem presentationMap_X :
    presentationMap k X = 1 ⊗ₜ[k[X]] root k := by
  apply (collisionEquiv k).injective
  simp [presentationMap, AdjoinRoot.mk_X]

@[simp] theorem presentationMap_C (a : Model k) :
    presentationMap k (C a) = a ⊗ₜ[k[X]] 1 := by
  change (collisionEquiv k).symm (AdjoinRoot.of (collisionPoly k) a) = _
  rw [← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes]
  rfl

/-- The original tensor multiplication evaluates the polynomial at the first root. -/
theorem diagonal_comp_presentationMap :
    (collisionMultiplication k[X] (Model k)).toRingHom.comp (presentationMap k) =
      evalRingHom (root k) := by
  ext a <;> simp [CollisionFoundations.diagonalMultiplication_tmul]

/-- The diagonal ideal is the image of `(y - x)` in the collision algebra. -/
theorem diagonalIdeal_eq_span :
    collisionObstructionIdeal k[X] (Model k) =
      Ideal.span {presentationMap k (X - C (root k))} := by
  change RingHom.ker (collisionMultiplication k[X] (Model k)).toRingHom = _
  let J := RingHom.ker (collisionMultiplication k[X] (Model k)).toRingHom
  change J = _
  calc
    J = (J.comap (presentationMap k)).map (presentationMap k) :=
      (Ideal.map_comap_of_surjective _ (presentationMap_surjective k) _).symm
    _ = _ := by
      dsimp only [J]
      rw [RingHom.comap_ker, diagonal_comp_presentationMap, ker_evalRingHom,
        Ideal.map_span, Set.image_singleton]

/-- Reducing `t` to zero in the model leaves the doubled point `k[x]/(x²)`. -/
def specialFiberEquiv :
    Model k ⧸ Ideal.span ({parameter k} : Set (Model k)) ≃+* AdjoinRoot ((X : k[X]) ^ 2) := by
  let I : Ideal k[X] := Ideal.span {X - C (0 : k)}
  let e : (k[X] ⧸ I) ≃+* k := (quotientSpanXSubCAlgEquiv (0 : k)).toRingEquiv
  have hI : Ideal.span ({parameter k} : Set (Model k)) = I.map (AdjoinRoot.of (basePoly k)) := by
    simp [I, parameter, Ideal.map_span]
  have hX : e (Ideal.Quotient.mk I X) = 0 := by
    change (quotientSpanXSubCAlgEquiv (0 : k))
      (Ideal.Quotient.mk (Ideal.span {X - C (0 : k)}) X) = 0
    rw [quotientSpanXSubCAlgEquiv_mk, eval_X]
  let fbar := (basePoly k).map (Ideal.Quotient.mk I)
  have q : (Model k ⧸ I.map (AdjoinRoot.of (basePoly k))) ≃+* AdjoinRoot fbar :=
    AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot I (basePoly k)
  have hbar : fbar.map e = (X : k[X]) ^ 2 := by
    simp [fbar, basePoly, hX]
  exact (Ideal.quotEquivOfEq hI).trans
    (q.trans (AdjoinRoot.mapRingEquiv e fbar _ (Associated.of_eq hbar)))

/-- The special fiber contains a nonzero square-zero class of `x`. -/
theorem specialFiber_root_nonzero_sq_zero [Nontrivial k] :
    AdjoinRoot.root ((X : k[X]) ^ 2) ≠ 0 ∧
      AdjoinRoot.root ((X : k[X]) ^ 2) ^ 2 = 0 := by
  constructor
  · rw [← AdjoinRoot.mk_X]
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X.pow 2) X_ne_zero (by simp)
  · rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

section

variable [CharP k 2]

theorem collisionPoly_factor :
    collisionPoly k = (X - C (root k)) * (X - C (root k) + C (parameter k)) := by
  have hroot : root k ^ 2 + parameter k * root k + parameter k = 0 := by
    have rel := AdjoinRoot.eval₂_root (basePoly k)
    change (X ^ 2 + C (X : k[X]) * X + C (X : k[X])).eval₂
      (AdjoinRoot.of (basePoly k)) (root k) = 0 at rel
    simpa only [parameter, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] using rel
  have hrel := congrArg (C : Model k →+* (Model k)[X]) hroot
  simp only [map_add, map_mul, map_pow, map_zero] at hrel
  have htwo : (2 : (Model k)[X]) = 0 := by
    calc
      (2 : (Model k)[X]) = algebraMap k ((Model k)[X]) (2 : k) := by rw [map_ofNat]
      _ = 0 := by rw [show (2 : k) = 0 from CharP.cast_eq_zero k 2, map_zero]
  have hpoly : collisionPoly k = X ^ 2 + C (parameter k) * X + C (parameter k) := by
    change (X ^ 2 + C (X : k[X]) * X + C (X : k[X])).map
      (AdjoinRoot.of (basePoly k)) = _
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C, parameter]
  rw [hpoly]
  linear_combination -hrel +
    (C (parameter k) + C (parameter k) * C (root k) + C (root k) * X) * htwo

/-- The second factor of the collision equation generates the annihilator
of the diagonal ideal. Cancellation takes place in the polynomial ring,
where the monic first factor is regular. -/
theorem diagonalIdeal_annihilator_eq_span :
    (collisionObstructionIdeal k[X] (Model k)).annihilator =
      Ideal.span {presentationMap k (X - C (root k) + C (parameter k))} := by
  rw [diagonalIdeal_eq_span]
  let f : (Model k)[X] := X - C (root k)
  let g : (Model k)[X] := f + C (parameter k)
  change (Ideal.span {presentationMap k f}).annihilator =
    Ideal.span {presentationMap k g}
  apply le_antisymm
  · intro z hz
    obtain ⟨p, rfl⟩ := presentationMap_surjective k z
    have hp : presentationMap k p * presentationMap k f = 0 :=
      Submodule.mem_annihilator.mp hz _ (Ideal.subset_span (Set.mem_singleton _))
    rw [← map_mul, presentationMap_eq_zero, collisionPoly_factor] at hp
    obtain ⟨q, hq⟩ := hp
    have hq' : p * f = f * g * q := hq
    have hp' : p = g * q := by
      apply (monic_X_sub_C (root k)).isRegular.1
      change f * p = f * (g * q)
      linear_combination hq'
    exact Ideal.mem_span_singleton.mpr ⟨presentationMap k q, by rw [hp', map_mul]⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    apply Submodule.mem_annihilator.mpr
    intro z hz
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hz
    have hzero : presentationMap k g * presentationMap k f = 0 := by
      rw [← map_mul, presentationMap_eq_zero, collisionPoly_factor]
      change f * g ∣ g * f
      rw [mul_comm g f]
    change presentationMap k g * (presentationMap k f * q) = 0
    rw [← mul_assoc, hzero, zero_mul]

/-- The collision Noether different at the chosen model is exactly `(t)`. -/
theorem collisionNoetherDifferentIdeal_eq_parameter :
    collisionNoetherDifferentIdeal k[X] (Model k) = Ideal.span {parameter k} := by
  change (collisionObstructionIdeal k[X] (Model k)).annihilator.map
    (collisionMultiplication k[X] (Model k)).toRingHom = _
  rw [diagonalIdeal_annihilator_eq_span, Ideal.map_span, Set.image_singleton]
  congr 2
  change ((collisionMultiplication k[X] (Model k)).toRingHom.comp (presentationMap k))
    (X - C (root k) + C (parameter k)) = _
  rw [diagonal_comp_presentationMap]
  simp

/-- The contact quotient of the actual collision algebra is the doubled
special fiber. -/
def collisionContactRingEquivSpecialFiber :
    CollisionContactRing k[X] (Model k) ≃+* AdjoinRoot ((X : k[X]) ^ 2) :=
  (collisionContactRingEquivDifferentQuotient k[X] (Model k)).trans
    ((Ideal.quotEquivOfEq (collisionNoetherDifferentIdeal_eq_parameter k)).trans
      (specialFiberEquiv k))

/-- The contact quotient retains the doubled structure of the special fiber. -/
theorem collisionContactRing_exists_nonzero_sq_zero [Nontrivial k] :
    ∃ z : CollisionContactRing k[X] (Model k), z ≠ 0 ∧ z ^ 2 = 0 := by
  let e := collisionContactRingEquivSpecialFiber k
  let x := AdjoinRoot.root ((X : k[X]) ^ 2)
  obtain ⟨hne, hsq⟩ := specialFiber_root_nonzero_sq_zero k
  refine ⟨e.symm x, ?_, ?_⟩
  · intro h
    exact hne (e.symm.injective (h.trans (map_zero e.symm).symm))
  · rw [← map_pow]
    change e.symm (AdjoinRoot.root ((X : k[X]) ^ 2) ^ 2) = 0
    rw [hsq, map_zero]

end

end HodgeConjecture.CharacteristicTwo
