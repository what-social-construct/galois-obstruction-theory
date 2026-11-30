module

public import GaloisObstructionTheory.Hodge.Correspondence.SplitScalarExtension
public import GaloisObstructionTheory.Hodge.Correspondence.Examples.SplitSpanGeometry
public import Mathlib.CategoryTheory.CommSq

@[expose] public section

/-!
# The three projections of a finite étale triple product

With the coordinate algebra associated to the right, the three projection maps insert a
unit in the unused tensor factor. Evaluation on split sheets identifies each map with the
corresponding projection on labels.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitPointGeometry

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

noncomputable section

universe u

variable (K C : Type u) [Field K] [CommRing C] [Algebra K C]

local notation "P" => C ⊗[K] C
local notation "T" => C ⊗[K] (C ⊗[K] C)
local notation "X₂" => Spec (CommRingCat.of P)
local notation "X₃" => Spec (CommRingCat.of T)

/-- Insert the unit in the third tensor factor. -/
def tripleCoordinate12 : P →ₐ[K] T :=
  Algebra.TensorProduct.map (AlgHom.id K C) Algebra.TensorProduct.includeLeft

/-- Insert the unit in the first tensor factor. -/
def tripleCoordinate23 : P →ₐ[K] T := Algebra.TensorProduct.includeRight

/-- Insert the unit in the middle tensor factor. -/
def tripleCoordinate13 : P →ₐ[K] T :=
  Algebra.TensorProduct.map (AlgHom.id K C) Algebra.TensorProduct.includeRight

/-- Keep the first two factors of a triple. -/
def tripleProjection12 : X₃ ⟶ X₂ := Spec.map (CommRingCat.ofHom (tripleCoordinate12 K C).toRingHom)

/-- Keep the last two factors of a triple. -/
def tripleProjection23 : X₃ ⟶ X₂ := Spec.map (CommRingCat.ofHom (tripleCoordinate23 K C).toRingHom)

/-- Keep the first and third factors of a triple. -/
def tripleProjection13 : X₃ ⟶ X₂ := Spec.map (CommRingCat.ofHom (tripleCoordinate13 K C).toRingHom)

private theorem tripleCoordinate_toBase (f : P →ₐ[K] T) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K P)) =
      Spec.map (CommRingCat.ofHom (algebraMap K T)) := by
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext f.comp_algebraMap

/-- The endpoint projection is a morphism over the ground field. -/
theorem tripleProjection13_toBase :
    tripleProjection13 K C ≫ Spec.map (CommRingCat.ofHom (algebraMap K P)) =
      Spec.map (CommRingCat.ofHom (algebraMap K T)) := tripleCoordinate_toBase K C _

private theorem isFinite_projection [Module.Finite K C] (f : P →ₐ[K] T) :
    IsFinite (Spec.map (CommRingCat.ofHom f.toRingHom)) := by
  apply (IsFinite.SpecMap_iff _).mpr
  apply RingHom.Finite.of_comp_finite (f := algebraMap K P)
  change (f.toRingHom.comp (algebraMap K P)).Finite
  rw [show f.toRingHom.comp (algebraMap K P) = algebraMap K T from f.comp_algebraMap]
  exact RingHom.finite_algebraMap.mpr inferInstance

private theorem etale_projection [Algebra.Etale K C] (f : P →ₐ[K] T) :
    Etale (Spec.map (CommRingCat.ofHom f.toRingHom)) := by
  let : Algebra.Etale K P := Algebra.Etale.comp K C P
  let : Algebra.Etale K T := Algebra.Etale.comp K C T
  let : Etale (Spec.map (CommRingCat.ofHom (algebraMap K P))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have : Etale (Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K P))) := by
    rw [tripleCoordinate_toBase]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  exact Etale.of_comp _ (Spec.map (CommRingCat.ofHom (algebraMap K P)))

instance [Module.Finite K C] : IsFinite (tripleProjection12 K C) := isFinite_projection K C _
instance [Module.Finite K C] : IsFinite (tripleProjection23 K C) := isFinite_projection K C _
instance [Module.Finite K C] : IsFinite (tripleProjection13 K C) := isFinite_projection K C _
instance [Algebra.Etale K C] : Etale (tripleProjection12 K C) := etale_projection K C _
instance [Algebra.Etale K C] : Etale (tripleProjection23 K C) := etale_projection K C _
instance [Algebra.Etale K C] : Etale (tripleProjection13 K C) := etale_projection K C _

private theorem splitProjection_natural
    {N A B S U : Type u} [Field N] [Algebra K N]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [Finite S] [Finite U]
    (u : U → S) (f : A →ₐ[K] B)
    (eA : N ⊗[K] A ≃ₐ[N] (S → N)) (eB : N ⊗[K] B ≃ₐ[N] (U → N))
    (h : ∀ a t, eA ((1 : N) ⊗ₜ[K] a) (u t) = eB ((1 : N) ⊗ₜ[K] f a) t) :
    CommSq (mapOfFunction N u) (splitScalarExtensionProjection K N B U eB)
      (splitScalarExtensionProjection K N A S eA) (Spec.map (CommRingCat.ofHom f.toRingHom)) := by
  constructor
  change Spec.map _ ≫
      (Spec.map (CommRingCat.ofHom eA.toRingEquiv.toRingHom) ≫ Spec.map _) =
    (Spec.map (CommRingCat.ofHom eB.toRingEquiv.toRingHom) ≫ Spec.map _) ≫ Spec.map _
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  funext t
  exact h a t

variable (N I : Type u) [Field N] [Algebra K N] [Finite I]

variable (evaluate : I → C →ₐ[K] N)
variable (splitPair : (N ⊗[K] (C ⊗[K] C)) ≃ₐ[N] ((I × I) → N))
  (pair_tmul : ∀ (n : N) (b : C ⊗[K] C) (s : I × I), splitPair (n ⊗ₜ[K] b) s =
    n * Algebra.TensorProduct.productMap (evaluate s.1) (evaluate s.2) b)
variable (splitTriple : (N ⊗[K] (C ⊗[K] (C ⊗[K] C))) ≃ₐ[N] ((I × I × I) → N))
  (triple_tmul : ∀ (n : N) (b : C ⊗[K] (C ⊗[K] C)) (t : I × I × I), splitTriple (n ⊗ₜ[K] b) t =
    n * Algebra.TensorProduct.productMap (evaluate t.1)
      (Algebra.TensorProduct.productMap (evaluate t.2.1) (evaluate t.2.2)) b)

include splitPair pair_tmul splitTriple triple_tmul

private theorem projection_square
    (u : I × I × I → I × I) (f : P →ₐ[K] T)
    (h : ∀ t, Algebra.TensorProduct.productMap (evaluate (u t).1) (evaluate (u t).2) =
      (Algebra.TensorProduct.productMap (evaluate t.1)
        (Algebra.TensorProduct.productMap (evaluate t.2.1) (evaluate t.2.2))).comp f) :
    CommSq (mapOfFunction N u) (splitScalarExtensionProjection K N T (I × I × I) splitTriple)
      (splitScalarExtensionProjection K N P (I × I) splitPair)
      (Spec.map (CommRingCat.ofHom f.toRingHom)) := by
  refine splitProjection_natural K u f splitPair splitTriple (fun a t ↦ ?_)
  exact (pair_tmul 1 a (u t)).trans
    ((congrArg (fun x : N ↦ 1 * x) (AlgHom.congr_fun (h t) a)).trans
      (triple_tmul 1 (f a) t).symm)

/-- Split scalar extension of the first pair projection. -/
theorem tripleProjection12_square :
    CommSq (mapOfFunction N (fun t : I × I × I ↦ (t.1, t.2.1)))
      (splitScalarExtensionProjection K N T _ splitTriple)
      (splitScalarExtensionProjection K N P _ splitPair) (tripleProjection12 K C) := by
  apply projection_square K C N I evaluate splitPair pair_tmul splitTriple triple_tmul
  intro t
  apply Algebra.TensorProduct.ext'
  intro a b
  simp [tripleCoordinate12, Algebra.TensorProduct.includeLeft_apply]

/-- Split scalar extension of the last pair projection. -/
theorem tripleProjection23_square :
    CommSq (mapOfFunction N (fun t : I × I × I ↦ (t.2.1, t.2.2)))
      (splitScalarExtensionProjection K N T _ splitTriple)
      (splitScalarExtensionProjection K N P _ splitPair) (tripleProjection23 K C) := by
  apply projection_square K C N I evaluate splitPair pair_tmul splitTriple triple_tmul
  intro t
  exact (Algebra.TensorProduct.productMap_right _ _).symm

/-- Split scalar extension of the endpoint projection. -/
theorem tripleProjection13_square :
    CommSq (mapOfFunction N (fun t : I × I × I ↦ (t.1, t.2.2)))
      (splitScalarExtensionProjection K N T _ splitTriple)
      (splitScalarExtensionProjection K N P _ splitPair) (tripleProjection13 K C) := by
  apply projection_square K C N I evaluate splitPair pair_tmul splitTriple triple_tmul
  intro t
  apply Algebra.TensorProduct.ext'
  intro a b
  simp [tripleCoordinate13, Algebra.TensorProduct.includeRight_apply]

end

end HodgeConjecture.SplitPointGeometry
