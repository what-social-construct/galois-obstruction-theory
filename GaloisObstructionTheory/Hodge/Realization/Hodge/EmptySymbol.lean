module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Exterior coefficients in dimension zero

The determinant and exterior product in the empty Grothendieck symbol both
equal one. On a test with zero tangent module the scalar projection of the
exterior algebra is an isomorphism.
-/

noncomputable section

namespace HodgeConjecture.HodgeDiagonal

variable {R S : Type*} [CommRing R] [CommRing S] {M : Type*} [AddCommGroup M] [Module R M]

/-- The coefficient of the empty symbol is one, over any coefficient ring and tangent module. -/
theorem emptySymbol_coefficient (A : Matrix (Fin 0) (Fin 0) R) (v : Fin 0 → M) :
    A.det • (exteriorPower.ιMulti R 0 v : ExteriorAlgebra R M) = 1 := by
  rw [Matrix.det_fin_zero, one_smul, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_zero_apply]

/-- When the tangent module is zero, every element of its exterior algebra is its scalar part. -/
theorem algebraMap_ordinaryScalar [Subsingleton M] (x : ExteriorAlgebra R M) :
    algebraMap R _ (ExteriorAlgebra.algebraMapInv x) = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [ExteriorAlgebra.algebraMap_leftInverse]
  | ι v =>
    have h : v = 0 := Subsingleton.elim _ _
    simp [h]
  | mul x y hx hy => simp [hx, hy]
  | add x y hx hy => simp [hx, hy]

/-- A map of exterior algebras over an algebra map commutes with scalar evaluation if its
source tangent module is zero. -/
theorem ordinaryScalar_map_of_algebraMap [Subsingleton M] {P : Type*}
    [AddCommGroup P] [Module S P] (f : R →+* S) (g : ExteriorAlgebra R M →+* ExteriorAlgebra S P)
    (hg : ∀ r, g (algebraMap R _ r) = algebraMap S _ (f r)) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.algebraMapInv (g x) = f (ExteriorAlgebra.algebraMapInv x) := by
  calc
    _ = ExteriorAlgebra.algebraMapInv (g (algebraMap R _ (ExteriorAlgebra.algebraMapInv x))) :=
      congrArg (fun t ↦ ExteriorAlgebra.algebraMapInv (g t)) (algebraMap_ordinaryScalar x).symm
    _ = _ := by rw [hg, ExteriorAlgebra.algebraMap_leftInverse]

end HodgeConjecture.HodgeDiagonal
