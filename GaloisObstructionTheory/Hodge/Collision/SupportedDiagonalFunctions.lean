module

public import GaloisObstructionTheory.Hodge.Collision.IdempotentComparison
public import GaloisObstructionTheory.Jacobian.General.Galois.CanonicalNormalClosure

@[expose] public section

/-!
# Regular functions supported on the collision diagonal

In the finite separable collision algebra, a function is supported on the
diagonal precisely when its residual restriction vanishes. Tensor
multiplication identifies this kernel with the field of the diagonal.
Under the collision product map, forgetting support is extension by zero
into the first coordinate.
-/

set_option autoImplicit false

namespace HodgeConjecture.SupportedDiagonalFunctions

noncomputable section

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

local notation "C" => CollisionAlgebra K L
local notation "R₀" => CollisionAlgebra K L ⧸ collisionOffDiagonalIdeal K L
local notation "q" => Ideal.Quotient.mkₐ L (collisionOffDiagonalIdeal K L)
local notation "μ" => (Algebra.TensorProduct.lmul'' K : CollisionAlgebra K L →ₐ[L] L)

/-- Regular functions on the collision algebra restricting to zero on the residual. -/
def diagonalSupport : Submodule L C := LinearMap.ker (q).toLinearMap

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

local notation "Φ" => finiteSeparableCollisionProductEquiv K L
local notation "eΔ" => finiteSeparableDiagonalIdempotent K L

/-- Restriction from the supported functions to the diagonal. Its inverse extends
a function on the diagonal by zero on the residual. -/
def diagonalEquiv : diagonalSupport K L ≃ₗ[L] L where
  toLinearMap := (μ).toLinearMap.comp (diagonalSupport K L).subtype
  invFun a := ⟨(Φ).symm (a, 0), by
    change (Φ ((Φ).symm (a, (0 : R₀)))).2 = 0
    rw [(Φ).apply_symm_apply]⟩
  left_inv x := by
    apply Subtype.ext
    apply (Φ).injective
    rw [(Φ).apply_symm_apply]
    have h₀ : q x.val = 0 := x.property
    exact Prod.ext rfl h₀.symm
  right_inv a := congrArg Prod.fst ((Φ).apply_symm_apply (a, 0))

/-- Under product coordinates, forgetting support is the inclusion into the first factor. -/
theorem forget_diagonal_square :
    (Φ).toLinearEquiv.toLinearMap.comp (diagonalSupport K L).subtype =
      (LinearMap.inl L L R₀).comp (diagonalEquiv K L).toLinearMap := by
  apply LinearMap.ext
  intro x
  exact Prod.ext rfl x.property

/-- The supported constant one has absolute function equal to the marked diagonal idempotent. -/
theorem forget_diagonalUnit :
    (((diagonalEquiv K L).symm 1 : diagonalSupport K L) : C) = eΔ := rfl

/-- Restriction to the diagonal followed by extension by zero acts by multiplication
by its supported unit. -/
theorem forget_diagonalRestriction (z : C) :
    (((diagonalEquiv K L).symm (μ z) : diagonalSupport K L) : C) = eΔ * z := by
  apply (Φ).injective
  change Φ ((Φ).symm (μ z, 0)) = Φ (eΔ * z)
  rw [(Φ).apply_symm_apply, map_mul, finiteSeparableCollisionProductEquiv_diagonalIdempotent]
  apply Prod.ext
  · change μ z = 1 * μ z
    rw [one_mul]
  · change 0 = 0 * q z
    rw [zero_mul]

/-- Field-valued sheet pairs determine every regular function on a finite separable
collision scheme. Its canonical normal closure already supplies a separating family. -/
theorem ext_fieldPairs {a b : C} (h : ∀ (N : Type u) [Field N] [Algebra K N]
    (i j : L →ₐ[K] N), CollisionIdeals.collisionPairEvaluation i j a =
      CollisionIdeals.collisionPairEvaluation i j b) : a = b := by
  let N := CollisionIdeals.CanonicalNormalClosure K L
  let D := CollisionIdeals.canonicalNormalClosureData K L
  let : FiniteDimensional K N := D.finiteNormal
  let : IsGalois K N := CollisionIdeals.canonicalNormalClosure_isGalois K L
  apply (CollisionIdeals.galoisPairEvaluationEquiv K L N D.embedding).injective
  apply Subtype.ext
  funext p
  exact h N p.1 p.2

/-- Vanishing at the unequal field-valued sheet pairs puts a regular function
in the kernel of restriction to the residual. -/
theorem mem_diagonalSupport_of_offDiagonal_fieldPairs {z : C}
    (h : ∀ (N : Type u) [Field N] [Algebra K N] (i j : L →ₐ[K] N), i ≠ j →
      CollisionIdeals.collisionPairEvaluation i j z = 0) : z ∈ diagonalSupport K L := by
  classical
  have hz : eΔ * z = z := by
    apply ext_fieldPairs K L
    intro N _ _ i j
    rw [map_mul, collisionPairEvaluation_diagonalIdempotent]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, h N i j hij]
  have hq : q eΔ = 0 := congrArg Prod.snd
    (finiteSeparableCollisionProductEquiv_diagonalIdempotent K L)
  change q z = 0
  rw [← hz, map_mul, hq, zero_mul]

/-- The two restrictions characterize the marked diagonal idempotent. -/
theorem eq_diagonalIdempotent_of_restrictions {z : C}
    (hΔ : μ z = 1) (h₀ : q z = 0) : z = eΔ := by
  apply (Φ).injective
  rw [finiteSeparableCollisionProductEquiv_diagonalIdempotent]
  exact Prod.ext hΔ h₀

/-- The complementary pair of restrictions characterizes the residual idempotent. -/
theorem eq_residualIdempotent_of_restrictions {z : C}
    (hΔ : μ z = 0) (h₀ : q z = 1) : z = 1 - eΔ := by
  apply (Φ).injective
  rw [map_sub, map_one, finiteSeparableCollisionProductEquiv_diagonalIdempotent]
  apply Prod.ext
  · change μ z = 1 - 1
    rwa [sub_self]
  · change q z = 1 - 0
    rwa [sub_zero]

end

end HodgeConjecture.SupportedDiagonalFunctions
