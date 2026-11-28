module

public import AffineK0.SchemeRank
public import GaloisObstructionTheory.Hodge.Realization.Chow.ReassemblyEulerCoordinates

@[expose] public section

/-!
# Perfect sheaves from bounded residue-field families

Apply derived sheafification to the reassembled complex. The finite
projective terms and strict bounds witness perfection on the ring side
of the affine criterion. The affine Euler formula computes the class of
this particular sheaf at every point.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HodgeConjecture.AffineK0

open AlgebraicGeometry CategoryTheory
open Stacks.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

noncomputable section

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (A : Type u) [CommRing A] [IsArtinianRing A] [_root_.IsReduced A]
local notation "Y" => Spec (CommRingCat.of A)

/-- Derived sheafification of the bounded finite-projective reassembly of a family. -/
def sheafifiedReassembly
    (F : ResiduePerfectK0.Family (fun x : Y ↦ ↥((Y).residueField x))) :
    PerfectDerivedCategory Y := by
  let Q := ResidueComplexReassembly.product A (fun x ↦ (F x).complex)
  let M := DerivedCategory.Q.obj Q
  refine ⟨(tilde.functor (CommRingCat.of A)).mapDerivedCategory.obj M, ?_⟩
  apply (AlgebraicGeometry.isPerfect_tilde_iff (R := CommRingCat.of A) M).mpr
  obtain ⟨a, b, ha, hb, hfin, hproj⟩ :=
    ResidueComplexReassembly.product_strict_bounds_finite_projective A F
  exact ⟨Q, a, b, ha, hb, hfin, hproj, ⟨Iso.refl _⟩⟩

/-- The fiber rank of the sheafified representative is the Euler rank of the original fiber. -/
theorem schemeRankEquiv_cls_sheafifiedReassembly
    (F : ResiduePerfectK0.Family (fun x : Y ↦ ↥((Y).residueField x))) (x : Y) :
    schemeRankEquiv A (Pretriangulated.K0.cls (sheafifiedReassembly A F)) x =
      (F x).complex.eulerChar := by
  let Q := ResidueComplexReassembly.product A (fun y ↦ (F y).complex)
  obtain ⟨a, b, ha, hb, hfin, hproj⟩ :=
    ResidueComplexReassembly.product_strict_bounds_finite_projective A F
  rw [schemeRankEquiv_cls A (sheafifiedReassembly A F) (DerivedCategory.Q.obj Q)
    Q a b ha hb hfin hproj ⟨Iso.refl _⟩ ⟨Iso.refl _⟩ x]
  simpa only [Q, zsmul_eq_mul, Int.cast_id] using
    (ResidueComplexReassembly.eulerChar_eq_sum_fiberRanks A F x a b ha hb).symm

end

end HodgeConjecture.AffineK0
