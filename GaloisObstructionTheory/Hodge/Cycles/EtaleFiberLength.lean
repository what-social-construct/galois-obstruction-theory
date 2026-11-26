module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.RingTheory.Length

/-!
# Local lengths of unramified scheme fibers

The stalk at a point of an unramified scheme fiber is a field. Its regular
module has length one, the multiplicity in degree-zero flat pullback.
-/

public section

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- Each point of the actual scheme fiber of an unramified morphism has local length one. -/
theorem fiberStalkLength_eq_one_of_formallyUnramified {X Y : Scheme.{u}} (f : X ⟶ Y)
    [FormallyUnramified f] [LocallyOfFiniteType f] (y : Y) (z : f.fiber y) :
    Module.length ((f.fiber y).presheaf.stalk z) ((f.fiber y).presheaf.stalk z) = 1 := by
  let p := f.fiberToSpecResidueField y
  have : FormallyUnramified p := MorphismProperty.of_isPullback (P := @FormallyUnramified)
    (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)) inferInstance
  have : LocallyOfFiniteType p := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
    (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)) inferInstance
  let R := (Spec (Y.residueField y)).presheaf.stalk (p z)
  let S := (f.fiber y).presheaf.stalk z
  have hR : IsField R := by
    change IsField ((Spec (Y.residueField y)).presheaf.stalk (f.fiberToSpecResidueField y z))
    rw [Scheme.Hom.fiberToSpecResidueField_apply]
    exact (stalkClosedPointIso _).commRingCatIsoToRingEquiv.isField (Field.toIsField _)
  let : Algebra R S := (p.stalkMap z).hom.toAlgebra
  have : IsLocalHom (algebraMap R S) :=
    inferInstanceAs (IsLocalHom (p.stalkMap z).hom)
  have : Algebra.EssFiniteType R S := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact LocallyOfFiniteType.stalkMap p z
  have : Algebra.FormallyUnramified R S := by
    rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
    exact FormallyUnramified.stalkMap p z
  have hmap : (IsLocalRing.maximalIdeal R).map (algebraMap R S) =
      IsLocalRing.maximalIdeal S := Algebra.FormallyUnramified.map_maximalIdeal
  have hS : IsField S := IsLocalRing.isField_iff_maximalIdeal_eq.mpr (by
    rw [← hmap, IsLocalRing.isField_iff_maximalIdeal_eq.mp hR, Ideal.map_bot])
  let : Field S := hS.toField
  exact Module.length_eq_one S S

end HodgeConjecture.SchemeCycles
