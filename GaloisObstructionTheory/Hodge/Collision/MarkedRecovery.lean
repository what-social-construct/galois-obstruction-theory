module

public import GaloisObstructionTheory.Hodge.Collision.FiniteSeparableDecomposition

@[expose] public section

/-!
# Recovery of the diagonal field from the marked collision algebra

The complement of the marked diagonal idempotent generates the kernel of
tensor multiplication. An algebra equivalence preserving the idempotent
therefore descends to an equivalence of the diagonal fields.
-/

set_option autoImplicit false

namespace HodgeConjecture

noncomputable section

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- The marked complementary idempotent generates the diagonal ideal. -/
theorem finiteSeparableComplementaryIdempotent_span_eq_ker :
    Ideal.span {1 - finiteSeparableDiagonalIdempotent K L} =
      RingHom.ker (collisionMultiplication K L).toRingHom := by
  refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr ?_) ?_
  · rw [RingHom.mem_ker]
    change Algebra.TensorProduct.lmul' K (1 - finiteSeparableDiagonalIdempotent K L) = 0
    simp
  · intro x hx
    have vanishes : finiteSeparableDiagonalIdempotent K L * x = 0 := by
      simpa only [smul_eq_mul] using
        (Submodule.mem_annihilator.mp (finiteSeparableDiagonalIdempotent_mem_annihilator K L))
          x hx
    refine Ideal.mem_span_singleton'.mpr ⟨x, ?_⟩
    rw [mul_sub, mul_one, mul_comm x (finiteSeparableDiagonalIdempotent K L), vanishes, sub_zero]

/-- The diagonal field as the quotient determined by the marked idempotent. -/
def finiteSeparableMarkedDiagonalQuotientEquiv :
    (CollisionAlgebra K L ⧸ Ideal.span {1 - finiteSeparableDiagonalIdempotent K L}) ≃ₐ[K] L :=
  (Ideal.quotientEquivAlgOfEq K (finiteSeparableComplementaryIdempotent_span_eq_ker K L)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (collisionMultiplication_surjective K L))

@[simp]
theorem finiteSeparableMarkedDiagonalQuotientEquiv_mk (x : CollisionAlgebra K L) :
    finiteSeparableMarkedDiagonalQuotientEquiv K L (Ideal.Quotient.mk _ x) =
      collisionMultiplication K L x := by
  simp only [finiteSeparableMarkedDiagonalQuotientEquiv, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk (f := collisionMultiplication K L)
    (collisionMultiplication_surjective K L) x

variable (L' : Type u) [Field L'] [Algebra K L']
  [FiniteDimensional K L'] [Algebra.IsSeparable K L']

/-- A marked collision equivalence induces a base-field algebra equivalence
of the diagonal fields. -/
def finiteSeparableFieldEquivOfMarkedCollision
    (e : CollisionAlgebra K L ≃ₐ[K] CollisionAlgebra K L')
    (he : e (finiteSeparableDiagonalIdempotent K L) = finiteSeparableDiagonalIdempotent K L') :
    L ≃ₐ[K] L' := by
  let I := Ideal.span {1 - finiteSeparableDiagonalIdempotent K L}
  let I' := Ideal.span {1 - finiteSeparableDiagonalIdempotent K L'}
  have mapIdeal : I' = I.map e.toRingHom := by
    change Ideal.span {1 - finiteSeparableDiagonalIdempotent K L'} =
      (Ideal.span {1 - finiteSeparableDiagonalIdempotent K L}).map e.toRingHom
    rw [Ideal.map_span, Set.image_singleton]
    simp [he]
  exact (finiteSeparableMarkedDiagonalQuotientEquiv K L).symm.trans
    ((Ideal.quotientEquivAlg I I' e mapIdeal).trans
      (finiteSeparableMarkedDiagonalQuotientEquiv K L'))

/-- The recovered equivalence intertwines the two tensor multiplication maps. -/
theorem finiteSeparableFieldEquivOfMarkedCollision_multiplication
    (e : CollisionAlgebra K L ≃ₐ[K] CollisionAlgebra K L')
    (he : e (finiteSeparableDiagonalIdempotent K L) = finiteSeparableDiagonalIdempotent K L')
    (x : CollisionAlgebra K L) :
    finiteSeparableFieldEquivOfMarkedCollision K L L' e he (collisionMultiplication K L x) =
      collisionMultiplication K L' (e x) := by
  have symmMk : (finiteSeparableMarkedDiagonalQuotientEquiv K L).symm
      (collisionMultiplication K L x) = Ideal.Quotient.mk _ x := by
    apply (finiteSeparableMarkedDiagonalQuotientEquiv K L).injective
    rw [AlgEquiv.apply_symm_apply, finiteSeparableMarkedDiagonalQuotientEquiv_mk]
  simp only [finiteSeparableFieldEquivOfMarkedCollision, AlgEquiv.trans_apply, symmMk,
    Ideal.quotientEquivAlg_mk,
    finiteSeparableMarkedDiagonalQuotientEquiv_mk]

/-- Tensoring a field equivalence with itself preserves the diagonal mark. -/
theorem tensorCongr_finiteSeparableDiagonalIdempotent (f : L ≃ₐ[K] L') :
    Algebra.TensorProduct.congr f f (finiteSeparableDiagonalIdempotent K L) =
      finiteSeparableDiagonalIdempotent K L' := by
  let g := Algebra.TensorProduct.congr f f
  have hμ : (collisionMultiplication K L').comp g.toAlgHom =
      f.toAlgHom.comp (collisionMultiplication K L) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp [g, collisionMultiplication]
  apply (finiteSeparableCollisionProductEquiv K L').injective
  rw [finiteSeparableCollisionProductEquiv_diagonalIdempotent]
  apply Prod.ext
  · change collisionMultiplication K L' (g _) = 1
    exact (DFunLike.congr_fun hμ _).trans
      ((congrArg f (finiteSeparableDiagonalIdempotent_multiplication K L)).trans (map_one f))
  · apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Submodule.mem_annihilator.mpr
    intro y hy
    obtain ⟨x, rfl⟩ := g.surjective y
    change g (finiteSeparableDiagonalIdempotent K L) * g x = 0
    change collisionMultiplication K L' (g x) = 0 at hy
    have hx : collisionMultiplication K L x = 0 :=
      f.injective (((DFunLike.congr_fun hμ x).symm.trans hy).trans (map_zero f).symm)
    rw [← map_mul]
    exact (congrArg g (Submodule.mem_annihilator.mp
      (finiteSeparableDiagonalIdempotent_mem_annihilator K L) x hx)).trans (map_zero g)

/-- Finite separable extensions are isomorphic over the base exactly when their
collision algebras admit a base-algebra equivalence preserving the diagonal mark. -/
theorem nonempty_fieldEquiv_iff_exists_markedCollisionEquiv :
    Nonempty (L ≃ₐ[K] L') ↔ ∃ e : CollisionAlgebra K L ≃ₐ[K] CollisionAlgebra K L',
      e (finiteSeparableDiagonalIdempotent K L) = finiteSeparableDiagonalIdempotent K L' := by
  constructor
  · rintro ⟨f⟩
    exact ⟨Algebra.TensorProduct.congr f f, tensorCongr_finiteSeparableDiagonalIdempotent K L L' f⟩
  · rintro ⟨e, he⟩
    exact ⟨finiteSeparableFieldEquivOfMarkedCollision K L L' e he⟩

end

end HodgeConjecture
