/-
Copyright (c) 2026 what-social-construct.
Released under the MIT license in GaloisObstructionTheory/Homotopical/LICENSE.
Adapted from lean/Laplacian/Grassmannian/Metric.lean in homotopical-encrypt
at commit 3ac164b2d1e3cdc2b75b3c2580902de403f65255.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Orthogonal projectors in Euclidean coordinates

The standard orthonormal basis transports orthogonal projection to matrix
multiplication. The image of that linear map recovers the subspace.
-/

set_option autoImplicit false

noncomputable section

namespace HomotopicalEncryption.Laplacian.Grassmannian

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The orthogonal projector in the standard orthonormal basis. -/
def orthProjMatrix (W : Submodule ℝ (EuclideanSpace ℝ n)) : Matrix n n ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
    (EuclideanSpace.basisFun n ℝ).toBasis W.starProjection.toLinearMap

theorem orthProjMatrix_mulVec (W : Submodule ℝ (EuclideanSpace ℝ n)) (b : n → ℝ) :
    (orthProjMatrix W).mulVec b = WithLp.ofLp (W.starProjection (WithLp.toLp 2 b)) := by
  have repr_eq (v : EuclideanSpace ℝ n) :
      ⇑((EuclideanSpace.basisFun n ℝ).toBasis.repr v) = WithLp.ofLp v := by
    funext i
    simp
  simpa only [orthProjMatrix, repr_eq, WithLp.ofLp_toLp, ContinuousLinearMap.coe_coe] using
    LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun n ℝ).toBasis
      (EuclideanSpace.basisFun n ℝ).toBasis W.starProjection.toLinearMap (WithLp.toLp 2 b)

/-- The linear map represented by the matrix has image equal to the subspace. -/
theorem range_toLin_orthProjMatrix (W : Submodule ℝ (EuclideanSpace ℝ n)) :
    LinearMap.range (Matrix.toLin (EuclideanSpace.basisFun n ℝ).toBasis
      (EuclideanSpace.basisFun n ℝ).toBasis (orthProjMatrix W)) = W := by
  rw [orthProjMatrix, Matrix.toLin_toMatrix]
  exact Submodule.range_starProjection W

theorem orthProjMatrix_injective : Function.Injective (orthProjMatrix (n := n)) := by
  intro U V h
  rw [← range_toLin_orthProjMatrix U, ← range_toLin_orthProjMatrix V, h]

end HomotopicalEncryption.Laplacian.Grassmannian
