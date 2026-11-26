module

public import GaloisObstructionTheory.Hodge.Boundary.ProjectorExtensionSupport
public import GaloisObstructionTheory.Hodge.Boundary.PrimeInertiaIndex
public import GaloisObstructionTheory.Hodge.Boundary.Normalization.PrimeInertia

@[expose] public section

/-!
# Inertia and extension of the diagonal projector

At a diagonal prime of the collision algebra, the splitting obstruction
detects failure of inertia saturation once the geometric height-one
inertia comparison is supplied. The same comparison detects whether a
denominator outside that prime clears the generic projector.

In a finite flat Galois prime tower, the comparison is supplied by the
relative index formula, including the inseparable residue factor.
-/

set_option autoImplicit false

namespace HodgeConjecture

open scoped nonZeroDivisors

universe u v

variable {B A : Type u} {CK AK R : Type*} {G : Type v}
variable [CommRing B] [IsDomain B] [CommRing A] [Algebra B A] [Group G]
variable [CommRing CK] [CommRing AK] [CommRing R]
variable [Algebra B CK] [Algebra (CollisionAlgebra B A) CK] [Algebra B AK] [Algebra A AK]
variable [Algebra B R] [IsScalarTower B (CollisionAlgebra B A) CK] [IsScalarTower B A AK]
variable [Module.IsTorsionFree B A] [Module.IsTorsionFree B (CollisionAlgebra B A)]
variable [IsLocalization (Algebra.algebraMapSubmonoid (CollisionAlgebra B A) B⁰) CK]
variable [IsLocalization (Algebra.algebraMapSubmonoid A B⁰) AK]
variable [Algebra.EssFiniteType B A]

variable (model : GenericProjectorModel (collisionMultiplication B A) CK AK R)
variable (P : PrimeSpectrum A) {I H : Subgroup G}

/-- Support on the diagonal detects failure of saturation of the marked sheet. -/
theorem collisionSplittingObstruction_mem_support_iff_not_inertiaSaturated
    (hInertia : HeightOneInertiaRealization B A G I H P.asIdeal) :
    PrimeSpectrum.comap (collisionMultiplication B A).toRingHom P ∈
        Module.support (CollisionAlgebra B A) model.SplittingObstruction ↔
      ¬ InertiaSaturated I H {baseSheet H} := by
  rw [model.diagonal_mem_support_splittingObstruction_iff]
  exact collisionDifferent_le_prime_iff_not_inertiaSaturated B A G I H P.asIdeal
    (collisionDifferentDetectsRamificationAt_of_essFiniteType B A P.asIdeal) hInertia

/-- The splitting obstruction at a diagonal point is nontrivial precisely
when the marked sheet is not inertia-saturated. -/
theorem collisionSplittingObstruction_localized_nontrivial_iff_not_inertiaSaturated
    (hInertia : HeightOneInertiaRealization B A G I H P.asIdeal) :
    Nontrivial (LocalizedModule
      (PrimeSpectrum.comap (collisionMultiplication B A).toRingHom P).asIdeal.primeCompl
      model.SplittingObstruction) ↔ ¬ InertiaSaturated I H {baseSheet H} :=
  Module.mem_support_iff.symm.trans
    (collisionSplittingObstruction_mem_support_iff_not_inertiaSaturated model P hInertia)

/-- Saturation of the marked sheet is equivalent to clearing the generic
projector by a denominator outside the chosen diagonal prime. -/
theorem collisionProjector_exists_denominator_iff_inertiaSaturated
    (hInertia : HeightOneInertiaRealization B A G I H P.asIdeal) :
    (∃ s ∉ (PrimeSpectrum.comap (collisionMultiplication B A).toRingHom P).asIdeal,
      ∃ c : CollisionAlgebra B A,
        algebraMap (CollisionAlgebra B A) CK c =
          algebraMap (CollisionAlgebra B A) CK s * model.idempotent) ↔
      InertiaSaturated I H {baseSheet H} := by
  classical
  rw [← model.notMem_support_splittingObstruction_iff,
    collisionSplittingObstruction_mem_support_iff_not_inertiaSaturated model P hInertia,
    not_not]

section PrimeTower

variable {T : Type*} [CommRing T] [IsDomain T] [IsDomain A]
variable [Algebra A T] [Algebra B T] [IsScalarTower B A T]
variable [Module.Finite B T] [Module.Finite A T] [Module.Flat B T] [Module.Flat A T]
variable [Finite G] [MulSemiringAction G T] [IsGaloisGroup G B T]
variable (H : Subgroup G) [IsGaloisGroup H A T]
variable (p : Ideal B) (Q : Ideal T) [p.IsPrime] [Q.IsPrime]
variable [P.asIdeal.LiesOver p] [Q.LiesOver P.asIdeal]

include p

/-- The localized obstruction in a finite flat Galois prime tower is nonzero
exactly when prime inertia moves the distinguished sheet. -/
theorem collisionSplittingObstruction_localized_nontrivial_iff_primeInertia_moves :
    Nontrivial (LocalizedModule
      (PrimeSpectrum.comap (collisionMultiplication B A).toRingHom P).asIdeal.primeCompl
      model.SplittingObstruction) ↔
      ¬ InertiaSaturated (NormalizationInertia.primeInertiaSubgroup (A := B) Q) H {baseSheet H} := by
  have hI : NormalizationInertia.primeInertiaSubgroup (A := B) Q = Q.inertia G := by
    ext σ
    rw [NormalizationInertia.mem_primeInertiaSubgroup_iff, Ideal.mem_inertia]
    exact ⟨And.right, fun h => ⟨Ideal.inertia_le_stabilizer (M := G) Q h, h⟩⟩
  rw [hI]
  exact collisionSplittingObstruction_localized_nontrivial_iff_not_inertiaSaturated model P
    (heightOneInertiaRealization_of_primeTower H p P.asIdeal Q)

end PrimeTower

end HodgeConjecture
