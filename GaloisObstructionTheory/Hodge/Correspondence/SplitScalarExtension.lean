module

public import GaloisObstructionTheory.Hodge.Correspondence.Examples.SplitPointMaps
public import GaloisObstructionTheory.Hodge.Correspondence.OrbitPoints
public import Mathlib.RingTheory.Etale.Field

@[expose] public section

/-!
# Scalar-extension projections in split coordinates

The map from the labelled split scheme to the base affine scheme comes
from tensor scalar extension and the chosen splitting. Split evaluation
identifies the image point with the orbit of its label.
-/

set_option autoImplicit false

namespace HodgeConjecture.SplitPointGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CollisionIdeals
open scoped TensorProduct

noncomputable section

universe u

variable (K N A S : Type u) [Field K] [Field N] [CommRing A]
  [Algebra K N] [Algebra K A] [Finite S]

/-- The projection to the original affine scheme through a split
presentation of its scalar extension. -/
def splitScalarExtensionProjection (split : N ⊗[K] A ≃ₐ[N] (S → N)) :
    scheme N S ⟶ Spec (CommRingCat.of A) :=
  (Scheme.Spec.mapIso split.toRingEquiv.toCommRingCatIso.op).hom ≫
    Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
      (Algebra.TensorProduct.includeRight : A →ₐ[K] N ⊗[K] A)))

instance splitScalarExtensionProjection_finite [FiniteDimensional K N]
    (split : N ⊗[K] A ≃ₐ[N] (S → N)) :
    IsFinite (splitScalarExtensionProjection K N A S split) := by
  let : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K N))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  rw [splitScalarExtensionProjection, ← pullbackSpecIso_inv_snd K N A]
  infer_instance

instance splitScalarExtensionProjection_etale [FiniteDimensional K N] [Algebra.IsSeparable K N]
    (split : N ⊗[K] A ≃ₐ[N] (S → N)) :
    Etale (splitScalarExtensionProjection K N A S split) := by
  let : Algebra.Etale K N := ⟨Algebra.FormallyEtale.of_isSeparable K N,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let : Etale (Spec.map (CommRingCat.ofHom (algebraMap K N))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  rw [splitScalarExtensionProjection, ← pullbackSpecIso_inv_snd K N A]
  infer_instance

/-- Scalar-extension projection sends a split point to its orbit. -/
theorem splitScalarExtensionProjection_point [FiniteDimensional K N] [IsGalois K N]
    [MulAction (N ≃ₐ[K] N) S]
    (evaluate : S → A →ₐ[K] N)
    (equivariant : ∀ (g : N ≃ₐ[K] N) s a, evaluate (g • s) a = g (evaluate s a))
    (split : N ⊗[K] A ≃ₐ[N] (S → N))
    (split_tmul : ∀ (n : N) (a : A) (s : S), split (n ⊗ₜ[K] a) s = n * evaluate s a)
    (s : S) :
    galoisPrimeSpectrumOrbitEquiv K N S
      (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
      ((splitScalarExtensionProjection K N A S split).base (labelEquivScheme N S s)) =
      Quotient.mk (MulAction.orbitRel (N ≃ₐ[K] N) S) s := by
  change galoisPrimeSpectrumOrbitEquiv K N S
    (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
    (PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : A →ₐ[K] N ⊗[K] A).toRingHom
      (PrimeSpectrum.comap split.toRingEquiv.toRingHom
        (PrimeSpectrum.comap (Pi.evalRingHom (fun _ : S ↦ N) s) (default : PrimeSpectrum N)))) = _
  rw [show (default : PrimeSpectrum N) = ⊥ from Subsingleton.elim _ _]
  simpa only [PrimeSpectrum.comap_comp_apply] using
    galoisPrimeSpectrumOrbitEquiv_comap_includeRight K N S evaluate equivariant split split_tmul s

end

end HodgeConjecture.SplitPointGeometry
