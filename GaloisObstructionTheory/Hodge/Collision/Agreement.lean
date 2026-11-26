module

public import GaloisObstructionTheory.Hodge.Collision.GlobalGeometry
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer

@[expose] public section

/-!
# Collision and agreement

The ambient collision is a pullback of the target diagonal. For two maps
with a common source, their equalizer is the cross collision of their two
graphs. Tagging the sources realizes this cross collision inside a single
self-fiber product.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

/-- The ambient collision square is the inverse image of the target
diagonal. -/
theorem collisionToAmbientProduct_isPullback {S X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) :
    IsPullback (collisionToAmbientProduct f g) (collisionFst f ≫ f)
      (pullback.map (f ≫ g) (f ≫ g) g g f f (𝟙 S) (by simp) (by simp))
      (pullback.diagonal g) := by
  simpa [collisionToAmbientProduct, pullback.mapDesc] using
    (pullback_map_diagonal_isPullback f f g).flip

section Tagged

variable {C : Type u} [Category.{v} C] {Z W : C} (a b : Z ⟶ W)
  [HasBinaryProduct Z W]

/-- The pullback of two graphs on the same source is their equalizer. -/
theorem equalizer_isPullback_graphs [HasEqualizer a b] :
    IsPullback (equalizer.ι a b) (equalizer.ι a b)
      (prod.lift (𝟙 Z) a) (prod.lift (𝟙 Z) b) := by
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · ext
    · simp
    · simpa only [Category.assoc, prod.lift_snd] using equalizer.condition a b
  · intro s
    have hsource : s.fst = s.snd := by simpa using s.condition =≫ prod.fst
    have htarget : s.fst ≫ a = s.snd ≫ b := by simpa using s.condition =≫ prod.snd
    exact equalizer.lift s.fst (by rwa [← hsource] at htarget)
  · intro s
    simp
  · intro s
    simpa using s.condition =≫ prod.fst
  · intro s m hm _
    apply equalizer.hom_ext
    simpa using hm

/-- On each tagged copy, retain the input and apply the corresponding map. -/
noncomputable def taggedComparisonMap [HasBinaryCoproduct Z Z] : Z ⨿ Z ⟶ Z ⨯ W :=
  coprod.desc (prod.lift (𝟙 Z) a) (prod.lift (𝟙 Z) b)

/-- The ordered cross block of the tagged collision is the agreement locus. -/
theorem equalizer_isPullback_taggedComparison [HasEqualizer a b] [HasBinaryCoproduct Z Z] :
    IsPullback (equalizer.ι a b) (equalizer.ι a b)
      (coprod.inl ≫ taggedComparisonMap a b) (coprod.inr ≫ taggedComparisonMap a b) := by
  simpa [taggedComparisonMap] using equalizer_isPullback_graphs a b

end Tagged

end HodgeConjecture
