import Lib.General.Geometry.EtaleCharts
import Mathlib.RingTheory.Etale.Field

/-!
# A zero-dimensional atlas for a finite separable extension

The affine functor represented by the extension has a single chart with
empty coordinate list. Its coordinate map is étale by finite separability.
-/

namespace HodgeConjecture.HodgeDiagonal

open CategoryTheory CommAlgCat New.Variety

noncomputable section

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The functor represented by the field extension. -/
abbrev fieldPoints := reprBy (of K L)

/-- Two points of an affine functor agree after a map exactly when the map
annihilates their coordinate differences. -/
theorem fieldPoints_separated : IsSeparatedFunctor (fieldPoints K L) := by
  constructor
  intro A x y
  refine ⟨Ideal.span (Set.range fun t : L ↦ x.down.hom t - y.down.hom t), ?_⟩
  intro B f
  change ULift.up (x.down ≫ f) = ULift.up (y.down ≫ f) ↔ _
  rw [ULift.up_inj, Ideal.span_le, Set.range_subset_iff]
  constructor
  · intro h t
    change f.hom (x.down.hom t - y.down.hom t) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun g : of K L ⟶ B ↦ g.hom t) h
  · intro h
    apply CommAlgCat.hom_ext
    ext t
    have ht : f.hom (x.down.hom t - y.down.hom t) = 0 := h t
    rw [map_sub, sub_eq_zero] at ht
    exact ht

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- On the whole affine scheme the empty tuple is a system of étale coordinates. -/
def fieldChart : EtaleChart 0 (fieldPoints K L) where
  coordRing := of K L
  point := ⟨𝟙 _⟩
  coordinate := Fin.elim0
  etale := by
    let : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
    let : Algebra.Etale K L := ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
    let e := MvPolynomial.isEmptyAlgEquiv K (Fin 0)
    have hc : MvPolynomial.aeval (R := K) (Fin.elim0 : Fin 0 → L) = (Algebra.ofId K L).comp e.toAlgHom := by
      ext i
      exact i.elim0
    rw [hc]
    exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective e.bijective)
      (RingHom.etale_algebraMap.mpr inferInstance)
  injective := by
    intro A f g h
    exact ULift.up_injective h
  isOpenSubfunctor := by
    intro A x
    refine ⟨⊤, fun B f ↦ ?_⟩
    rw [Ideal.map_top]
    exact iff_of_true ⟨⟨x.down ≫ f⟩, rfl⟩ rfl

/-- A single zero-dimensional chart covers all field-valued points. -/
theorem fieldPoints_hasAtlas : HasAtlas 0 (fieldPoints K L) where
  toIsSeparatedFunctor := fieldPoints_separated K L
  exists_finite_charts := by
    refine ⟨1, fun _ ↦ fieldChart K L, fun B _ p ↦ ⟨0, ?_⟩⟩
    exact (fieldChart K L).mem_locus_iff.mpr ⟨p.down, rfl⟩

end

end HodgeConjecture.HodgeDiagonal
