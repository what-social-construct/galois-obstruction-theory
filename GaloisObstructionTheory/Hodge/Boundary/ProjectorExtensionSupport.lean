module

public import GaloisObstructionTheory.Hodge.Boundary.ProjectorExtension
public import GaloisObstructionTheory.Hodge.Boundary.NoetherDifferentRamification
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Support

@[expose] public section

/-!
# Support of the projector-extension obstruction

At a prime of the model, extending the diagonal projector is a
denominator-clearing condition. At a diagonal prime, the obstruction is
supported along the zero locus of the different of the augmentation.
-/

set_option autoImplicit false

namespace HodgeConjecture.GenericProjectorModel

open scoped nonZeroDivisors

variable {B C A CK AK R : Type*}
variable [CommRing B] [CommRing C] [CommRing A] [CommRing CK] [CommRing AK] [CommRing R]
variable [Algebra B C] [Algebra B A] [Algebra B CK] [Algebra C CK]
variable [Algebra B AK] [Algebra A AK] [Algebra B R]
variable {μ : C →ₐ[B] A} (model : GenericProjectorModel μ CK AK R)

/-- A local projector extends precisely when a denominator outside the prime clears it. -/
theorem notMem_support_splittingObstruction_iff (Q : PrimeSpectrum C) :
    Q ∉ Module.support C model.SplittingObstruction ↔
      ∃ s ∉ Q.asIdeal, ∃ c : C,
        algebraMap C CK c = algebraMap C CK s * model.idempotent := by
  rw [Module.notMem_support_iff']
  constructor
  · intro h
    obtain ⟨s, hs, hzero⟩ := h (model.classMap 1)
    refine ⟨s, hs, (model.classMap_eq_zero_iff s).mp ?_⟩
    simpa only [← map_smul, smul_eq_mul, mul_one] using hzero
  · rintro ⟨s, hs, c, hc⟩ z
    have hzero := (model.classMap_eq_zero_iff s).mpr ⟨c, hc⟩
    obtain ⟨d, rfl⟩ := model.classMap_surjective z
    refine ⟨s, hs, ?_⟩
    rw [← map_smul, smul_eq_mul, mul_comm s d, ← smul_eq_mul, map_smul, hzero, smul_zero]

variable [IsScalarTower B C CK] [IsDomain B]
variable [Module.IsTorsionFree B C] [Module.IsTorsionFree B A] [IsScalarTower B A AK]
variable [IsLocalization (Algebra.algebraMapSubmonoid C B⁰) CK]
variable [IsLocalization (Algebra.algebraMapSubmonoid A B⁰) AK]

/-- The support on the diagonal is the zero locus of the different of the augmentation. -/
theorem diagonal_mem_support_splittingObstruction_iff (P : PrimeSpectrum A) :
    PrimeSpectrum.comap μ.toRingHom P ∈ Module.support C model.SplittingObstruction ↔
      noetherDifferentIdeal μ.toRingHom ≤ P.asIdeal := by
  rw [model.splittingObstructionEquivContactC.support_eq, Module.support_of_algebra,
    Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  change contactIdeal (RingHom.ker μ.toRingHom) ≤ P.asIdeal.comap μ.toRingHom ↔ _
  rw [contactIdeal, sup_le_iff, noetherDifferentIdeal, Ideal.map_le_iff_le_comap]
  exact and_iff_right (by
    intro x hx
    change μ.toRingHom x ∈ P.asIdeal
    rw [RingHom.mem_ker.mp hx]
    exact P.asIdeal.zero_mem)

/-- All support lies on the diagonal image of the zero locus of the different. -/
theorem support_splittingObstruction (hμ : Function.Surjective μ) :
    Module.support C model.SplittingObstruction =
      PrimeSpectrum.comap μ.toRingHom '' PrimeSpectrum.zeroLocus
        (noetherDifferentIdeal μ.toRingHom : Set A) := by
  rw [model.splittingObstructionEquivContactC.support_eq, Module.support_of_algebra,
    Ideal.Quotient.algebraMap_eq, Ideal.mk_ker,
    image_comap_zeroLocus_eq_zeroLocus_comap A μ.toRingHom hμ,
    ← contactQuotientMap_ker μ.toRingHom hμ, contactQuotientMap, ← RingHom.comap_ker, Ideal.mk_ker]

end HodgeConjecture.GenericProjectorModel

namespace HodgeConjecture

open scoped nonZeroDivisors

universe u

variable {B A : Type u} {CK AK R : Type*}
variable [CommRing B] [IsDomain B] [CommRing A] [Algebra B A]
variable [CommRing CK] [CommRing AK] [CommRing R]
variable [Algebra B CK] [Algebra (CollisionAlgebra B A) CK] [Algebra B AK] [Algebra A AK]
variable [Algebra B R] [IsScalarTower B (CollisionAlgebra B A) CK] [IsScalarTower B A AK]
variable [Module.IsTorsionFree B A] [Module.IsTorsionFree B (CollisionAlgebra B A)]
variable [IsLocalization (Algebra.algebraMapSubmonoid (CollisionAlgebra B A) B⁰) CK]
variable [IsLocalization (Algebra.algebraMapSubmonoid A B⁰) AK]

/-- The localized splitting obstruction detects non-unramifiedness on the diagonal. -/
theorem collisionSplittingObstruction_mem_support_iff_not_unramified
    [Algebra.EssFiniteType B A]
    (model : GenericProjectorModel (collisionMultiplication B A) CK AK R)
    (P : PrimeSpectrum A) :
    PrimeSpectrum.comap (collisionMultiplication B A).toRingHom P ∈
        Module.support (CollisionAlgebra B A) model.SplittingObstruction ↔
      ¬ Algebra.IsUnramifiedAt B P.asIdeal := by
  rw [model.diagonal_mem_support_splittingObstruction_iff]
  exact collisionDifferentDetectsRamificationAt_of_essFiniteType B A P.asIdeal

end HodgeConjecture
