/-
Copyright (c) 2026 what-social-construct.
Released under the MIT license in ../../Homotopical/LICENSE.
The permutation action and its matrix commutation criterion are adapted from
lean/PvsNP/FiniteSymmetry.lean in P-VS-NP at commit
96fa380608e2ac9af02e088f1484b2f8acd98da9.
-/
module

public import GaloisObstructionTheory.Hodge.LinearAlgebra.OrbitMatrices
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# The algebra of invariant matrices

The invariant submodule is closed under matrix multiplication and contains
the identity. Its action on coefficient functions identifies the resulting
algebra with the centralizer of the permutation action.
-/

set_option autoImplicit false

namespace HodgeConjecture.OrbitMatrices

open scoped BigOperators

variable {G S : Type*} [Group G] [MulAction G S]

/-- Inverse pullback is the left permutation action on coefficient functions. -/
def permutationMap (g : G) : (S → ℚ) →ₗ[ℚ] (S → ℚ) where
  toFun v := fun j => v (g⁻¹ • j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem permutationMap_apply (g : G) (v : S → ℚ) (j : S) :
    permutationMap g v j = v (g⁻¹ • j) := rfl

theorem permutationMap_one :
    permutationMap (1 : G) = LinearMap.id (R := ℚ) (M := S → ℚ) := by
  apply LinearMap.ext
  intro v
  funext j
  simp

theorem permutationMap_mul (g h : G) :
    permutationMap (S := S) (g * h) = (permutationMap g).comp (permutationMap h) := by
  apply LinearMap.ext
  intro v
  funext j
  simp [mul_inv_rev, mul_smul]

/-- Rows are targets and columns are sources. Simultaneous invariance of
the entries is equivalent to commuting with the permutation action. -/
theorem invariant_iff_mulVec_commutes [Fintype S] (A : Matrix S S ℚ) :
    A ∈ InvariantMatrices G S ↔
      ∀ (g : G) (v : S → ℚ),
        A.mulVec (permutationMap g v) = permutationMap g (A.mulVec v) := by
  constructor
  · intro invariant g v
    funext j
    change (∑ i : S, A j i * v (g⁻¹ • i)) = ∑ i : S, A (g⁻¹ • j) i * v i
    calc
      _ = ∑ i : S, A j (g • i) * v (g⁻¹ • (g • i)) :=
        (Equiv.sum_comp (MulAction.toPerm (β := S) g)
          (fun i => A j i * v (g⁻¹ • i))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        have h := invariant g (g⁻¹ • j) i
        rw [smul_inv_smul] at h
        rw [inv_smul_smul, h]
  · intro commutes
    change ∀ (g : G) (j i : S), A (g • j) (g • i) = A j i
    intro g j i
    classical
    have basisMoved : permutationMap g (Pi.single i (1 : ℚ)) = Pi.single (g • i) 1 := by
      funext k
      have h : (g⁻¹ • k = i) ↔ k = g • i := by
        constructor
        · intro hk
          rw [← hk, smul_inv_smul]
        · intro hk
          rw [hk, inv_smul_smul]
      simp [Pi.single_apply, h]
    have h := congrFun (commutes g (Pi.single i 1)) (g • j)
    rw [basisMoved, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    simpa using h

variable (G S) [Fintype S] [DecidableEq S]

/-- The submodule of invariant matrices, with the usual matrix product and unit. -/
def invariantMatrixAlgebra : Subalgebra ℚ (Matrix S S ℚ) :=
  (InvariantMatrices G S).toSubalgebra (by
    intro g j i
    have h : g • j = g • i ↔ j = i := (MulAction.toPerm (β := S) g).injective.eq_iff
    simp only [Matrix.one_apply, h]) (by
    intro A B hA hB g j i
    simp only [Matrix.mul_apply]
    symm
    refine Fintype.sum_equiv (MulAction.toPerm (β := S) g) _ _ (fun k ↦ ?_)
    change A j k * B k i = A (g • j) (g • k) * B (g • k) (g • i)
    rw [hA g j k, hB g k i])

@[simp]
theorem invariantMatrixAlgebra_toSubmodule :
    (invariantMatrixAlgebra G S).toSubmodule = InvariantMatrices G S :=
  Submodule.toSubalgebra_toSubmodule _ _ _

/-- The invariant matrix subalgebra maps onto the centralizer of the permutation action. -/
theorem invariantMatrixAlgebra_map_eq_centralizer :
    (invariantMatrixAlgebra G S).map (Matrix.toLinAlgEquiv' (R := ℚ)).toAlgHom =
      Subalgebra.centralizer ℚ (Set.range (permutationMap (G := G) (S := S))) := by
  ext f
  rw [Subalgebra.mem_map, Subalgebra.mem_centralizer_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩ _ ⟨g, rfl⟩
    apply LinearMap.ext
    intro v
    simpa only [Module.End.mul_apply, AlgEquiv.coe_toAlgHom, Matrix.toLinAlgEquiv'_apply] using
      (((invariant_iff_mulVec_commutes (G := G) A).mp hA) g v).symm
  · intro hf
    refine ⟨Matrix.toLinAlgEquiv'.symm f, ?_, AlgEquiv.apply_symm_apply _ _⟩
    apply (invariant_iff_mulVec_commutes (G := G) _).mpr
    intro g v
    simp only [← Matrix.toLinAlgEquiv'_apply, AlgEquiv.apply_symm_apply]
    exact (LinearMap.congr_fun (hf (permutationMap g) ⟨g, rfl⟩) v).symm

/-- The standard matrix action gives an algebra equivalence with the
endomorphisms of the permutation module commuting with the action. -/
def invariantMatrixCentralizerEquiv :
    invariantMatrixAlgebra G S ≃ₐ[ℚ]
      Subalgebra.centralizer ℚ (Set.range (permutationMap (G := G) (S := S))) :=
  ((Matrix.toLinAlgEquiv' (R := ℚ)).subalgebraMap (invariantMatrixAlgebra G S)).trans
    (Subalgebra.equivOfEq _ _ (invariantMatrixAlgebra_map_eq_centralizer G S))

end HodgeConjecture.OrbitMatrices
