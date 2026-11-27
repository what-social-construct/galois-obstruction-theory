module

public import GaloisObstructionTheory.Hodge.Collision.ArtinianComplexFibers
public import GaloisObstructionTheory.Hodge.Realization.Chow.ResiduePerfectK0
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

/-!
# Bounded cochain complexes over the scheme residue fields

Extending scalars from the coordinate ring to a residue field takes a
finite module to a finite-dimensional vector space. The same finite set
of degrees bounds every fiber complex. Thus a bounded complex of finite
modules gives a family of representatives in the residue-field presentation
of the Grothendieck group.
-/

set_option autoImplicit false

namespace HodgeConjecture.ArtinianComplexFibers

open AlgebraicGeometry
open scoped TensorProduct

noncomputable section

universe u

variable (A : Type u) [CommRing A] (E : CochainComplex (ModuleCat.{u} A) ℤ)
  (degrees : Finset ℤ) (termFinite : ∀ i, Module.Finite A (E.X i))
  (zeroOutside : ∀ i ∉ degrees, Subsingleton (E.X i))

local notation "X" => Spec (CommRingCat.of A)

attribute [local instance] affineResidueAlgebra

/-- The bounded residue-field representatives of a bounded complex of finite modules. -/
def boundedFiberFamily : ResiduePerfectK0.Family (fun x : X ↦ ↥((X).residueField x)) :=
  fun x ↦
    { complex := fiber A x E
      degrees := degrees
      termFinite := fun i ↦ by
        let : Module.Finite A (E.X i) := termFinite i
        exact Module.Finite.base_change A ((X).residueField x) (E.X i)
      zeroOutside := fun i hi ↦ by
        let : Subsingleton (E.X i) := zeroOutside i hi
        change Subsingleton (((X).residueField x) ⊗[A] (E.X i))
        infer_instance }

@[simp] theorem boundedFiberFamily_complex (x : X) :
    (boundedFiberFamily A E degrees termFinite zeroOutside x).complex = fiber A x E := rfl

@[simp] theorem boundedFiberFamily_degrees (x : X) :
    (boundedFiberFamily A E degrees termFinite zeroOutside x).degrees = degrees := rfl

end

end HodgeConjecture.ArtinianComplexFibers
