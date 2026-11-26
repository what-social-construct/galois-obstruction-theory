module

public import GaloisObstructionTheory.Hodge.Boundary.ProjectorExtension
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

@[expose] public section

/-!
# Localizing the diagonal quotient

For a surjective scalar map `C → A` and a prime `P` of `A`, localizing the
`C`-module `A / D` at the inverse image of `P` gives `A_P / D A_P`.
For the splitting obstruction, the comparison sends the local class of
`ce` to the image of `μ(c)` in this quotient for the Noether different `D`.
-/

set_option autoImplicit false

namespace HodgeConjecture

open Algebra
open scoped nonZeroDivisors

noncomputable section

variable {C A : Type*} [CommRing C] [CommRing A]

/-- The ideal quotient of the local ring of the diagonal. -/
abbrev DiagonalQuotientAtPrime (D : Ideal A) (P : PrimeSpectrum A) :=
  Localization.AtPrime P.asIdeal ⧸ D.map (algebraMap A (Localization.AtPrime P.asIdeal))

/-- Localization followed by quotienting by the extension of `D`. -/
def diagonalQuotientAtPrimeMap (D : Ideal A) (P : PrimeSpectrum A) :
    (A ⧸ D) →ₗ[A] DiagonalQuotientAtPrime D P :=
  let AP := Localization.AtPrime P.asIdeal
  let f := Algebra.linearMap A AP
  let e := Submodule.quotEquivOfEq _ _ (Ideal.localized'_eq_map AP P.asIdeal.primeCompl D)
  (e.restrictScalars A).toLinearMap.comp (D.toLocalizedQuotient' AP P.asIdeal.primeCompl f)

@[simp] theorem diagonalQuotientAtPrimeMap_mk (D : Ideal A) (P : PrimeSpectrum A) (a : A) :
    diagonalQuotientAtPrimeMap D P (Ideal.Quotient.mk D a) =
      Ideal.Quotient.mk _ (algebraMap A (Localization.AtPrime P.asIdeal) a) := by
  unfold diagonalQuotientAtPrimeMap
  rfl

instance (D : Ideal A) (P : PrimeSpectrum A) :
    IsLocalizedModule P.asIdeal.primeCompl (diagonalQuotientAtPrimeMap D P) := by
  unfold diagonalQuotientAtPrimeMap
  apply IsLocalizedModule.of_linearEquiv

section Restriction

variable [Algebra C A]

/-- The quotient map still localizes after restricting scalars through a
surjection. The prime complement in `A` is the image of the prime
complement at its inverse image in `C`. -/
theorem diagonalQuotientAtPrimeMap_restrictScalars_isLocalizedModule
    (h : Function.Surjective (algebraMap C A)) (D : Ideal A) (P : PrimeSpectrum A) :
    IsLocalizedModule (PrimeSpectrum.comap (algebraMap C A) P).asIdeal.primeCompl
      ((diagonalQuotientAtPrimeMap D P).restrictScalars C) := by
  let S := (PrimeSpectrum.comap (algebraMap C A) P).asIdeal.primeCompl
  have hS : Algebra.algebraMapSubmonoid A S = P.asIdeal.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective (algebraMap C A) h P.asIdeal
  let : IsLocalizedModule (Algebra.algebraMapSubmonoid A S) (diagonalQuotientAtPrimeMap D P) :=
    hS.symm ▸ inferInstanceAs (IsLocalizedModule P.asIdeal.primeCompl (diagonalQuotientAtPrimeMap D P))
  exact IsLocalizedModule.restrictScalars S (diagonalQuotientAtPrimeMap D P)

/-- The localized diagonal quotient, with its `C`-module structure carried
through the surjective scalar map. -/
def localizedDiagonalQuotientEquivAtPrime
    (h : Function.Surjective (algebraMap C A)) (D : Ideal A) (P : PrimeSpectrum A) :
    LocalizedModule (PrimeSpectrum.comap (algebraMap C A) P).asIdeal.primeCompl (A ⧸ D) ≃ₗ[C]
      DiagonalQuotientAtPrime D P := by
  let S := (PrimeSpectrum.comap (algebraMap C A) P).asIdeal.primeCompl
  letI := diagonalQuotientAtPrimeMap_restrictScalars_isLocalizedModule h D P
  exact IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S _)
    ((diagonalQuotientAtPrimeMap D P).restrictScalars C)

end Restriction

namespace GenericProjectorModel

variable {B CK AK R : Type*}
variable [CommRing B] [CommRing CK] [CommRing AK] [CommRing R]
variable [Algebra B C] [Algebra B A] [Algebra B CK] [Algebra C CK]
variable [Algebra B AK] [Algebra A AK] [Algebra B R]
variable [IsDomain B] [Module.IsTorsionFree B C] [Module.IsTorsionFree B A]
variable [IsScalarTower B C CK] [IsScalarTower B A AK]
variable [IsLocalization (Algebra.algebraMapSubmonoid C B⁰) CK]
variable [IsLocalization (Algebra.algebraMapSubmonoid A B⁰) AK]

variable {μ : C →ₐ[B] A} (model : GenericProjectorModel μ CK AK R)

/-- The different-quotient realization is linear over `C` via the augmentation. -/
def splittingObstructionEquivDifferentC (hμ : Function.Surjective μ) :
    letI : Algebra C A := μ.toRingHom.toAlgebra
    model.SplittingObstruction ≃ₗ[C] A ⧸ noetherDifferentIdeal μ.toRingHom := by
  letI : Algebra C A := μ.toRingHom.toAlgebra
  refine { (model.splittingObstructionEquivDifferent hμ).toAddEquiv with map_smul' := ?_ }
  intro c z
  change model.splittingObstructionEquivDifferent hμ (c • z) =
    c • model.splittingObstructionEquivDifferent hμ z
  rw [model.splittingObstructionEquivDifferent_smul, Algebra.smul_def]
  rfl

/-- The localization map from the splitting obstruction to the quotient of `A_P`. -/
def splittingObstructionAtPrimeMap (hμ : Function.Surjective μ) (P : PrimeSpectrum A) :
    letI : Algebra C A := μ.toRingHom.toAlgebra
    model.SplittingObstruction →ₗ[C] DiagonalQuotientAtPrime (noetherDifferentIdeal μ.toRingHom) P := by
  letI : Algebra C A := μ.toRingHom.toAlgebra
  exact ((diagonalQuotientAtPrimeMap (noetherDifferentIdeal μ.toRingHom) P).restrictScalars C).comp
    (model.splittingObstructionEquivDifferentC hμ).toLinearMap

/-- The map to the local diagonal quotient presents localization at the prime
of `C` lying under `P`. -/
theorem splittingObstructionAtPrimeMap_isLocalizedModule
    (hμ : Function.Surjective μ) (P : PrimeSpectrum A) :
    letI : Algebra C A := μ.toRingHom.toAlgebra
    IsLocalizedModule (PrimeSpectrum.comap μ.toRingHom P).asIdeal.primeCompl
      (model.splittingObstructionAtPrimeMap hμ P) := by
  let : Algebra C A := μ.toRingHom.toAlgebra
  let S := (PrimeSpectrum.comap μ.toRingHom P).asIdeal.primeCompl
  let f := (diagonalQuotientAtPrimeMap (noetherDifferentIdeal μ.toRingHom) P).restrictScalars C
  have h : Function.Surjective (algebraMap C A) := hμ
  let : IsLocalizedModule S f :=
    diagonalQuotientAtPrimeMap_restrictScalars_isLocalizedModule h (noetherDifferentIdeal μ.toRingHom) P
  exact IsLocalizedModule.of_linearEquiv_right S f (model.splittingObstructionEquivDifferentC hμ)

/-- The splitting obstruction localized at the inverse image of `P` is the
quotient of `A_P` by the extension of the Noether different. -/
def splittingObstructionLocalizedEquivDifferentAtPrime
    (hμ : Function.Surjective μ) (P : PrimeSpectrum A) :
    letI : Algebra C A := μ.toRingHom.toAlgebra
    LocalizedModule (PrimeSpectrum.comap μ.toRingHom P).asIdeal.primeCompl
      model.SplittingObstruction ≃ₗ[C] DiagonalQuotientAtPrime (noetherDifferentIdeal μ.toRingHom) P := by
  letI : Algebra C A := μ.toRingHom.toAlgebra
  let S := (PrimeSpectrum.comap μ.toRingHom P).asIdeal.primeCompl
  letI := model.splittingObstructionAtPrimeMap_isLocalizedModule hμ P
  exact IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S _)
    (model.splittingObstructionAtPrimeMap hμ P)

@[simp] theorem splittingObstructionLocalizedEquivDifferentAtPrime_classMap
    (hμ : Function.Surjective μ) (P : PrimeSpectrum A) (c : C) :
    model.splittingObstructionLocalizedEquivDifferentAtPrime hμ P
      (LocalizedModule.mkLinearMap (PrimeSpectrum.comap μ.toRingHom P).asIdeal.primeCompl _
        (model.classMap c)) =
      Ideal.Quotient.mk _ (algebraMap A (Localization.AtPrime P.asIdeal) (μ c)) := by
  unfold splittingObstructionLocalizedEquivDifferentAtPrime
  dsimp only
  rw [IsLocalizedModule.linearEquiv_apply]
  change diagonalQuotientAtPrimeMap (noetherDifferentIdeal μ.toRingHom) P
    (model.splittingObstructionEquivDifferent hμ (model.classMap c)) = _
  rw [model.splittingObstructionEquivDifferent_classMap, diagonalQuotientAtPrimeMap_mk]

end GenericProjectorModel

end

end HodgeConjecture
