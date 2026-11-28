module

public import AffineK0.RingRank
public import StacksFrontier.AlgebraicGeometry.Perfect.GrothendieckGroupAffine.Perfect

@[expose] public noncomputable section

/-! # Euler ranks in the sheaf-defined affine Grothendieck group -/

namespace HodgeConjecture.AffineK0

open AlgebraicGeometry CategoryTheory
open Stacks.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] affineResidueAlgebra

variable (A : Type u) [CommRing A]

local notation "R" => CommRingCat.of A
local notation "X" => Spec (CommRingCat.of A)
local notation "κ" => Scheme.residueField (Spec (CommRingCat.of A))

/-- The affine Euler equivalence of Stacks Tag 0FDH. -/
def affineEulerEquiv : Pretriangulated.K0 (PerfectDerivedCategory X) ≃+ _root_.K0 A :=
  (Stacks.AlgebraicGeometry.GrothendieckGroupAffine.exists_addEquiv_K0_perfectDerivedCategory_spec R).choose

variable [IsArtinianRing A] [_root_.IsReduced A]

/-- The group of sheaf-defined perfect complexes on Spec A, in Euler-rank coordinates. -/
def schemeRankEquiv : Pretriangulated.K0 (PerfectDerivedCategory X) ≃+ (X → ℤ) :=
  (affineEulerEquiv A).trans (ringRankEquiv A)

/-- On a bounded finite-projective representative, the coordinate at x is the
alternating sum of the dimensions of the terms after extension to κ(x). -/
theorem schemeRankEquiv_cls (K : PerfectDerivedCategory X)
    (M : DerivedCategory (ModuleCat.{u} A)) (Q : CochainComplex (ModuleCat.{u} A) ℤ)
    (a b : ℤ) (ha : Q.IsStrictlyGE a) (hb : Q.IsStrictlyLE b)
    (hfinite : ∀ i, Module.Finite A (Q.X i)) (hprojective : ∀ i, Module.Projective A (Q.X i))
    (hM : Nonempty (M ≅ DerivedCategory.Q.obj Q))
    (hK : Nonempty (K.obj ≅ (tilde.functor R).mapDerivedCategory.obj M)) (x : X) :
    schemeRankEquiv A (Pretriangulated.K0.cls K) x = ∑ i ∈ Finset.Icc a b,
      (i.negOnePow : ℤ) • (Module.finrank (κ x) (TensorProduct A (κ x) (Q.X i)) : ℤ) := by
  have h := (Stacks.AlgebraicGeometry.GrothendieckGroupAffine.exists_addEquiv_K0_perfectDerivedCategory_spec R).choose_spec
    K M Q a b ha hb hfinite hprojective hM hK
  have hh := congrArg (fun z : _root_.K0 A ↦ ringRankEquiv A z x) h
  simpa only [schemeRankEquiv, affineEulerEquiv, AddEquiv.trans_apply, map_sum,
    map_zsmul, Finset.sum_apply, Pi.smul_apply, ringRankEquiv_mk] using hh

end HodgeConjecture.AffineK0
