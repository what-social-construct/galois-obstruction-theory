module

public import GaloisObstructionTheory.Hodge.Realization.Chow.ResiduePerfectK0

@[expose] public section

/-!
# The Grothendieck group of bounded complex families on split points

On a split scheme the residue-field presentation specializes to the constant
family of fields. Its quasi-isomorphism and mapping-cone relations and its
universal property are recorded here in the split notation.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitPerfectK0

open SplitEulerRank

universe u v

variable {K S : Type u} [Field K]

export ResiduePerfectK0 (HasQuasiIso IsCone)

/-- A family of pointwise quasi-isomorphisms over the fixed field. -/
abbrev QuasiRelated (E F : S → BoundedComplex K) : Prop :=
  ResiduePerfectK0.QuasiRelated (k := fun _ : S ↦ K) E F

/-- A family of mapping-cone triangles over the fixed field. -/
abbrev ConeTriple (E F G : S → BoundedComplex K) : Prop :=
  ResiduePerfectK0.ConeTriple (k := fun _ : S ↦ K) E F G

/-- The defining relations specialized to the constant family of fields. -/
abbrev Relation : FreeAbelianGroup (S → BoundedComplex K) → Prop :=
  ResiduePerfectK0.Relation (k := fun _ : S ↦ K)

namespace Relation

theorem quasi {E F : S → BoundedComplex K} (h : QuasiRelated E F) :
    Relation (FreeAbelianGroup.of E - FreeAbelianGroup.of F) :=
  ResiduePerfectK0.Relation.quasi h

theorem cone {E F G : S → BoundedComplex K} (h : ConeTriple E F G) :
    Relation (FreeAbelianGroup.of G - (FreeAbelianGroup.of F - FreeAbelianGroup.of E)) :=
  ResiduePerfectK0.Relation.cone h

end Relation

variable (K S)

/-- The subgroup of relations for bounded complexes over split points. -/
abbrev relations := ResiduePerfectK0.relations (fun _ : S ↦ K)

/-- The cone presentation of the Grothendieck group for a finite split scheme. -/
abbrev K0 := ResiduePerfectK0.K0 (fun _ : S ↦ K)

variable {K S}

/-- The virtual class of a family of bounded representatives. -/
abbrev ofFamily (E : S → BoundedComplex K) : K0 K S :=
  ResiduePerfectK0.ofFamily (k := fun _ : S ↦ K) E

theorem ofFamily_quasi {E F : S → BoundedComplex K} (h : QuasiRelated E F) :
    ofFamily E = ofFamily F := ResiduePerfectK0.ofFamily_quasi h

theorem ofFamily_cone {E F G : S → BoundedComplex K} (h : ConeTriple E F G) :
    ofFamily G = ofFamily F - ofFamily E := ResiduePerfectK0.ofFamily_cone h

variable {A : Type v} [AddCommGroup A]

/-- An invariant respecting the two relations extends additively to split virtual classes. -/
abbrev lift (v : (S → BoundedComplex K) → A)
    (hq : ∀ {E F}, QuasiRelated E F → v E = v F)
    (hc : ∀ {E F G}, ConeTriple E F G → v G = v F - v E) : K0 K S →+ A :=
  ResiduePerfectK0.lift (k := fun _ : S ↦ K) v hq hc

@[simp] theorem lift_ofFamily (v : (S → BoundedComplex K) → A) (hq hc)
    (E : S → BoundedComplex K) : lift v hq hc (ofFamily E) = v E :=
  ResiduePerfectK0.lift_ofFamily (k := fun _ : S ↦ K) v hq hc E

/-- Additive maps on split virtual classes are determined by their values on families. -/
theorem hom_ext {f g : K0 K S →+ A} (h : ∀ E, f (ofFamily E) = g (ofFamily E)) : f = g :=
  ResiduePerfectK0.hom_ext h

end HodgeConjecture.SplitPerfectK0
