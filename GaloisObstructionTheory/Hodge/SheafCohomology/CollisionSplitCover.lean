module

public import GaloisObstructionTheory.Hodge.Collision.AffineGeometry
public import GaloisObstructionTheory.Jacobian.General.Galois.SplitEvaluation

@[expose] public section

/-!
# The open cover of the split collision

The split pair evaluation determines a coproduct of copies of the splitting
field spectrum. Its inclusions are sections of the structure morphism.
They give a disjoint open cover, with base changes given by pullback of the cover.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CollisionIdeals
open scoped TensorProduct

noncomputable section

universe u

variable (K L N : Type u) [Field K] [Field L] [Field N]
  [Algebra K L] [Algebra K N] [FiniteDimensional K L] [Algebra.IsSeparable K L]

variable (hsplit : ∀ a : L, ((minpoly K a).map (algebraMap K N)).Splits)

/-- The scalar-extended collision is the actual coproduct of the pair sheets. -/
def splitCollisionSchemeIso :
    (∐ fun _ : (L →ₐ[K] N) × (L →ₐ[K] N) ↦ Spec (.of N)) ≅
      pullback (affineCollisionMap K N) (affineCollisionMap K (CollisionAlgebra K L)) :=
  asIso (sigmaSpec (fun _ : (L →ₐ[K] N) × (L →ₐ[K] N) ↦ CommRingCat.of N)) ≪≫
    Scheme.Spec.mapIso
      (splitPairEvaluationEquiv K L N hsplit).toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso K N (CollisionAlgebra K L)).symm

/-- The open cover by pair sheets on the split collision. Use pullback₁ to
obtain its base change along any scheme morphism into the split collision. -/
def splitCollisionOpenCover :
    (pullback (affineCollisionMap K N) (affineCollisionMap K (CollisionAlgebra K L))).OpenCover :=
  (sigmaOpenCover _).pushforwardIso (splitCollisionSchemeIso K L N hsplit).hom

/-- Inclusion of the sheet indexed by a pair of embeddings. -/
def splitCollisionSection (ij : (L →ₐ[K] N) × (L →ₐ[K] N)) :
    Spec (.of N) ⟶ pullback (affineCollisionMap K N)
      (affineCollisionMap K (CollisionAlgebra K L)) :=
  Sigma.ι (fun _ : (L →ₐ[K] N) × (L →ₐ[K] N) ↦ Spec (.of N)) ij ≫
    (splitCollisionSchemeIso K L N hsplit).hom

@[simp]
theorem splitCollisionOpenCover_f (ij : (L →ₐ[K] N) × (L →ₐ[K] N)) :
    (splitCollisionOpenCover K L N hsplit).f ij = splitCollisionSection K L N hsplit ij :=
  rfl

instance (ij : (L →ₐ[K] N) × (L →ₐ[K] N)) :
    IsOpenImmersion (splitCollisionSection K L N hsplit ij) := by
  rw [← splitCollisionOpenCover_f]
  infer_instance

/-- The sheet ranges jointly cover the split collision. -/
theorem splitCollisionSection_cover :
    (⋃ ij, Set.range (splitCollisionSection K L N hsplit ij)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, y, hy⟩ := (splitCollisionOpenCover K L N hsplit).exists_eq x
  exact Set.mem_iUnion.mpr ⟨i, y, hy⟩

/-- Distinct sheet ranges are disjoint. -/
theorem splitCollisionSection_disjoint :
    Pairwise (fun i j ↦ Disjoint (Set.range (splitCollisionSection K L N hsplit i))
      (Set.range (splitCollisionSection K L N hsplit j))) := by
  intro i j hij
  simp only [splitCollisionSection, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  apply Set.disjoint_image_of_injective (splitCollisionSchemeIso K L N hsplit).hom.homeomorph.injective
  simpa only [Scheme.Hom.coe_opensRange] using
    TopologicalSpace.Opens.coe_disjoint.mpr
      (disjoint_opensRange_sigmaι (fun _ ↦ Spec (.of N)) i j hij)

private theorem splitCollisionSection_spec (ij : (L →ₐ[K] N) × (L →ₐ[K] N)) :
    splitCollisionSection K L N hsplit ij =
      Spec.map ((splitPairEvaluationEquiv K L N hsplit).toRingEquiv.toCommRingCatIso.hom ≫
        CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ N) ij)) ≫
      (pullbackSpecIso K N (CollisionAlgebra K L)).inv := by
  simp only [splitCollisionSection, splitCollisionSchemeIso, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, ι_sigmaSpec_assoc]
  rw [Spec.map_comp]
  rfl

@[reassoc (attr := simp)]
theorem splitCollisionSection_fst (ij : (L →ₐ[K] N) × (L →ₐ[K] N)) :
    splitCollisionSection K L N hsplit ij ≫ pullback.fst _ _ = 𝟙 _ := by
  rw [splitCollisionSection_spec, Category.assoc]
  simp only [affineCollisionMap, pullbackSpecIso_inv_fst, ← Spec.map_comp]
  rw [← Spec.map_id, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro n
  change splitPairEvaluationEquiv K L N hsplit (n ⊗ₜ[K] 1) ij = n
  simp

@[reassoc (attr := simp)]
theorem splitCollisionSection_snd (ij : (L →ₐ[K] N) × (L →ₐ[K] N)) :
    splitCollisionSection K L N hsplit ij ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (collisionPairEvaluation ij.1 ij.2).toRingHom) := by
  rw [splitCollisionSection_spec, Category.assoc]
  simp only [affineCollisionMap, pullbackSpecIso_inv_snd, ← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  change splitPairEvaluationEquiv K L N hsplit (1 ⊗ₜ[K] z) ij =
    collisionPairEvaluation ij.1 ij.2 z
  simp

/-- Distinct sheets have empty overlap. The same argument applies to
any scheme mapping into the overlap after base change. -/
theorem splitCollisionSection_emptyOverlap {i j : (L →ₐ[K] N) × (L →ₐ[K] N)}
    (hij : i ≠ j) :
    IsEmpty ↑(pullback (splitCollisionSection K L N hsplit i)
      (splitCollisionSection K L N hsplit j) : Scheme.{u}) := by
  refine isEmpty_of_commSq_sigmaι_of_ne (g := fun _ ↦ Spec (.of N))
    (a := pullback.fst (splitCollisionSection K L N hsplit i)
      (splitCollisionSection K L N hsplit j))
    (b := pullback.snd (splitCollisionSection K L N hsplit i)
      (splitCollisionSection K L N hsplit j)) ⟨?_⟩ hij
  rw [← cancel_mono (splitCollisionSchemeIso K L N hsplit).hom, Category.assoc, Category.assoc]
  exact pullback.condition

end

end HodgeConjecture
