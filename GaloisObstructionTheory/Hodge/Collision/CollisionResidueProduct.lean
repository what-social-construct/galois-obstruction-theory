module

public import GaloisObstructionTheory.Hodge.Collision.FactorResidueField
public import GaloisObstructionTheory.Hodge.Collision.ResidueProductProjectors
public import GaloisObstructionTheory.Jacobian.General.Galois.CollisionDoubleCosetProduct
public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public section

/-!
# The collision algebra in scheme residue-field coordinates

Affine evaluation identifies the tensor square with the product of its
scheme residue fields as an algebra over the left tensor factor. Multiplication
is the coordinate at its kernel. In a marked Galois splitting field the
double-coset factors give all the scheme points, and their field isomorphisms
carry affine evaluation to the corresponding fixed-field projections.
-/

set_option autoImplicit false

namespace HodgeConjecture.CollisionResidues

open AlgebraicGeometry CollisionIdeals
open scoped TensorProduct CollisionIdeals

noncomputable section

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

local notation "C" => CollisionAlgebra K L
local notation "Y" => Spec (CommRingCat.of (CollisionAlgebra K L))

/-- The tensor square of a finite field extension is Artinian. -/
theorem artinianRing : IsArtinianRing C := IsArtinianRing.of_finite K C

variable [Algebra.IsSeparable K L]

/-- Separability makes the tensor square reduced. -/
theorem reducedRing : _root_.IsReduced C := by
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  exact Algebra.FormallyUnramified.isReduced_of_field L C

attribute [local instance] artinianRing reducedRing affineResidueAlgebra

/-- The canonical product, with scalars from the first tensor factor. -/
def productEquiv : C ≃ₐ[L] ((y : Y) → (Y).residueField y) :=
  artinianResidueProductAlgEquiv C L

@[simp] theorem productEquiv_apply (a : C) (y : Y) :
    productEquiv K L a y = affineResidueEvaluation C y a :=
  artinianResidueProductEquiv_apply C a y

local notation "μ" => AlgHom.toRingHom (collisionMultiplication K L)

/-- The image of the diagonal is the single point defined by the kernel of multiplication. -/
theorem range_diagonalInclusion :
    Set.range (affineCollisionSpecDiagonalInclusion K L) = {fieldFactorPoint (μ)} := by
  rw [affineCollisionSpecDiagonalInclusion_eq]
  change Set.range (PrimeSpectrum.comap (μ)) = _
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    exact comap_eq_fieldFactorPoint (μ) s
  · intro hy
    exact ⟨⊥, (comap_eq_fieldFactorPoint (μ) ⊥).trans (Set.mem_singleton_iff.mp hy).symm⟩

/-- At the kernel of multiplication the scheme residue field canonically recovers the source field. -/
def diagonalResidueEquiv : (Y).residueField (fieldFactorPoint (μ)) ≃ₐ[L] L :=
  fieldFactorResidueAlgEquiv (Algebra.TensorProduct.lmul'' K : C →ₐ[L] L)
    (collisionMultiplication_surjective K L)

@[simp] theorem diagonalResidueEquiv_apply (a : C) :
    diagonalResidueEquiv K L (productEquiv K L a (fieldFactorPoint (μ))) = collisionMultiplication K L a := by
  rw [productEquiv_apply]
  exact fieldFactorResidueAlgEquiv_evaluation (Algebra.TensorProduct.lmul'' K : C →ₐ[L] L)
    (collisionMultiplication_surjective K L) a

variable (N : Type u) [Field N] [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
  (ι : L →ₐ[K] N)

local notation "Q" => CollisionDoubleCosets K L N ι
local notation "F" => collisionDoubleCosetField K L N ι
local notation "P" => collisionDoubleCosetProductEquiv K L N ι
local notation "H" => IntermediateField.fixingSubgroup (AlgHom.fieldRange ι)

/-- The projection of the tensor square onto the chosen fixed field of a double coset. -/
def factorProjection (q : Q) : C →ₐ[L] (F) q :=
  (Pi.evalAlgHom L (fun r : Q ↦ (F) r) q).comp (P).toAlgHom

theorem factorProjection_surjective (q : Q) : Function.Surjective (factorProjection K L N ι q) :=
  (Function.surjective_eval q).comp (P).surjective

/-- A double coset indexes the closed point whose ideal is the kernel of its field projection. -/
def doubleCosetPointEquiv : Q ≃ Y := Equiv.ofBijective
    (fun q ↦ fieldFactorPoint (factorProjection K L N ι q).toRingHom) <| by
  let : Finite Q := Finite.of_surjective (DoubleCoset.mk H H)
    (fun q ↦ ⟨_, collisionDoubleCosetRep_mk K L N ι q⟩)
  let e := ((Equiv.sigmaUnique Q (fun q ↦ PrimeSpectrum ((F) q))).symm.trans
    (Equiv.ofBijective (PrimeSpectrum.sigmaToPi (fun q : Q ↦ (F) q))
      (PrimeSpectrum.sigmaToPi_bijective _))).trans
    (PrimeSpectrum.comapEquiv (P).toRingEquiv).toEquiv.symm
  have he : (fun q ↦ fieldFactorPoint (factorProjection K L N ι q).toRingHom) = ⇑e := by
    funext q
    exact (comap_eq_fieldFactorPoint (factorProjection K L N ι q).toRingHom
      (default : PrimeSpectrum ((F) q))).symm
  rw [he]
  exact e.bijective

@[simp] theorem doubleCosetPointEquiv_apply (q : Q) :
    doubleCosetPointEquiv K L N ι q = fieldFactorPoint (factorProjection K L N ι q).toRingHom := rfl

/-- Evaluation in the chosen double-coset factor supplies the field isomorphism at its point. -/
def doubleCosetResidueEquiv (q : Q) :
    (Y).residueField (doubleCosetPointEquiv K L N ι q) ≃ₐ[L] (F) q :=
  fieldFactorResidueAlgEquiv (factorProjection K L N ι q) (factorProjection_surjective K L N ι q)

@[simp] theorem doubleCosetResidueEquiv_apply (a : C) (q : Q) :
    doubleCosetResidueEquiv K L N ι q (productEquiv K L a (doubleCosetPointEquiv K L N ι q)) =
      (P) a q := by
  rw [productEquiv_apply]
  exact fieldFactorResidueAlgEquiv_evaluation (factorProjection K L N ι q)
    (factorProjection_surjective K L N ι q) a

/-- Reindex the residue fields by double cosets and apply the corresponding field isomorphisms. -/
def toDoubleCosetProduct : ((y : Y) → (Y).residueField y) ≃ₐ[L] ((q : Q) → (F) q) :=
  (AlgEquiv.piCongrLeft L (fun y : Y ↦ ↥((Y).residueField y))
    (doubleCosetPointEquiv K L N ι)).symm.trans
    (AlgEquiv.piCongrRight (fun q ↦ doubleCosetResidueEquiv K L N ι q))

/-- After coordinate transport, the intrinsic residue product equals the marked fixed-field product. -/
theorem productEquiv_trans_toDoubleCosetProduct :
    (productEquiv K L).trans (toDoubleCosetProduct K L N ι) = (P) := by
  apply AlgEquiv.ext
  intro a
  funext q
  exact doubleCosetResidueEquiv_apply K L N ι a q

/-- The identity double coset gives the actual point defined by tensor multiplication. -/
theorem doubleCosetPointEquiv_one :
    doubleCosetPointEquiv K L N ι (DoubleCoset.mk H H (1 : N ≃ₐ[K] N)) = fieldFactorPoint (μ) := by
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro a
  change (P) a (DoubleCoset.mk H H (1 : N ≃ₐ[K] N)) = 0 ↔ collisionMultiplication K L a = 0
  have h : ((P) a (DoubleCoset.mk H H (1 : N ≃ₐ[K] N)) : N) = ι (collisionMultiplication K L a) :=
    collisionDoubleCosetProductEquiv_one K L N ι a
  constructor
  · intro ha
    apply ι.injective
    exact h.symm.trans ((congrArg Subtype.val ha).trans (map_zero ι).symm)
  · intro ha
    apply Subtype.ext
    exact h.trans ((congrArg ι ha).trans (map_zero ι))

end

end HodgeConjecture.CollisionResidues
