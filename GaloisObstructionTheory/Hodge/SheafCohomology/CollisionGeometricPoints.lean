module

public import GaloisObstructionTheory.Hodge.Collision.AffineGeometry
public import GaloisObstructionTheory.Jacobian.General.FiberProduct.Evaluation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Normal.Closure

@[expose] public section

/-!
# Geometric points of an affine collision

Points of the collision spectrum over the base are pairs of points of
the original affine scheme. For field coefficients these are pairs of
embeddings. The relative diagonal picks out the equal pairs. Over an
extension of a normal closure, automorphisms act on the pairs by
restriction to that closure.
-/

set_option autoImplicit false

namespace HodgeConjecture

open Algebra AlgebraicGeometry CategoryTheory CollisionIdeals
open scoped TensorProduct

noncomputable section

universe u

variable (K A L Ω Ω' : Type u)
  [CommRing K] [CommRing A] [CommRing L] [CommRing Ω] [CommRing Ω']
  [Algebra K A] [Algebra K L] [Algebra K Ω] [Algebra K Ω']

/-- Ω-valued points of Spec A over Spec K. -/
abbrev AffineAlgebraPoint :=
  Over.mk (affineCollisionMap K Ω) ⟶ Over.mk (affineCollisionMap K A)

/-- Fully faithful affine spectrum identifies algebra maps with points
over the spectrum of the base ring. -/
def affineAlgebraPointEquiv : (A →ₐ[K] Ω) ≃ AffineAlgebraPoint K A Ω where
  toFun f := Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K A)) =
      Spec.map (CommRingCat.ofHom (algebraMap K Ω))
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext f.commutes)))
  invFun x := {
    toRingHom := (Spec.preimage x.left).hom
    commutes' k := by
      have base := congrArg (fun f : Spec (.of Ω) ⟶ Spec (.of K) =>
        (Spec.preimage f).hom k) (Over.w x)
      simpa [affineCollisionMap] using base }
  left_inv f := by
    ext a
    change (Spec.preimage (Spec.map (CommRingCat.ofHom f.toRingHom))).hom a = f a
    simp
  right_inv x := by
    apply Over.OverMorphism.ext
    exact Spec.map_preimage x.left

/-- The product of two restrictions along the tensor inclusions is the
inverse to pair evaluation. -/
def collisionPairEvaluationEquiv :
    (L →ₐ[K] Ω) × (L →ₐ[K] Ω) ≃ (CollisionAlgebra K L →ₐ[K] Ω) where
  toFun ij := collisionPairEvaluation ij.1 ij.2
  invFun f := (f.comp TensorProduct.includeLeft, f.comp TensorProduct.includeRight)
  left_inv ij := by
    simp [collisionPairEvaluation]
  right_inv f := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [collisionPairEvaluation_tmul]
    change f (a ⊗ₜ[K] 1) * f (1 ⊗ₜ[K] b) = f (a ⊗ₜ[K] b)
    rw [← map_mul, TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Points of the collision spectrum over Spec K are pairs of points of
Spec L over Spec K. For a field target these are pairs of embeddings. -/
def collisionGeometricPointEquiv :
    (L →ₐ[K] Ω) × (L →ₐ[K] Ω) ≃ AffineAlgebraPoint K (CollisionAlgebra K L) Ω :=
  (collisionPairEvaluationEquiv K L Ω).trans (affineAlgebraPointEquiv K _ Ω)

/-- Covariance in the coefficient algebra. In particular, a Galois
automorphism acts on collision points by postcomposing both embeddings. -/
theorem collisionGeometricPointEquiv_postcomp (f : Ω →ₐ[K] Ω')
    (ij : (L →ₐ[K] Ω) × (L →ₐ[K] Ω)) :
    collisionGeometricPointEquiv K L Ω' (f.comp ij.1, f.comp ij.2) =
      affineAlgebraPointEquiv K Ω Ω' f ≫ collisionGeometricPointEquiv K L Ω ij := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (collisionPairEvaluation _ _).toRingHom) =
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (collisionPairEvaluation ij.1 ij.2).toRingHom)
  rw [collisionPairEvaluation_postcomp, ← Spec.map_comp]
  rfl

/-- The affine diagonal expressed in the tensor-product spectrum. -/
def collisionDiagonalPointMap :
    AffineAlgebraPoint K (CollisionAlgebra K L) L :=
  affineAlgebraPointEquiv K _ L (collisionMultiplication K L)

/-- An equal pair gives the corresponding point of the diagonal. -/
theorem collisionGeometricPointEquiv_diagonal (i : L →ₐ[K] Ω) :
    collisionGeometricPointEquiv K L Ω (i, i) =
      affineAlgebraPointEquiv K L Ω i ≫ collisionDiagonalPointMap K L := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (collisionPairEvaluation i i).toRingHom) =
    Spec.map (CommRingCat.ofHom i.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (collisionMultiplication K L).toRingHom)
  rw [collisionPairEvaluation_diagonal, ← Spec.map_comp]
  rfl

/-- Under the spectrum identification, the displayed map is the relative
diagonal into the actual self-pullback. -/
theorem collisionDiagonalPointMap_relativeDiagonal :
    (collisionDiagonalPointMap K L).left ≫ (affineSelfCollisionSpecIso K L).inv =
      affineCollisionDiagonal K L :=
  (affineCollisionDiagonal_eq K L).symm

/-- Exactly the equal pairs are points that factor through the diagonal
over the base. -/
theorem collisionGeometricPointEquiv_diagonal_iff
    (ij : (L →ₐ[K] Ω) × (L →ₐ[K] Ω)) :
    (∃ x : AffineAlgebraPoint K L Ω,
        x ≫ collisionDiagonalPointMap K L = collisionGeometricPointEquiv K L Ω ij) ↔
      ij.1 = ij.2 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨i, rfl⟩ := (affineAlgebraPointEquiv K L Ω).surjective x
    rw [← collisionGeometricPointEquiv_diagonal] at hx
    rw [← (collisionGeometricPointEquiv K L Ω).injective hx]
  · rintro hij
    obtain ⟨i, j⟩ := ij
    change i = j at hij
    subst j
    exact ⟨affineAlgebraPointEquiv K L Ω i, (collisionGeometricPointEquiv_diagonal K L Ω i).symm⟩

section NormalClosure

variable (K L N Ω : Type u) [Field K] [Field L] [Field N] [Field Ω]
  [Algebra K L] [Algebra K N] [Algebra K Ω] [Algebra N Ω] [IsScalarTower K N Ω]
  [Algebra.IsAlgebraic K L] [IsNormalClosure K L N]

/-- Over any extension of the normal closure, the geometric points are
indexed by pairs of embeddings into that closure. -/
def normalClosureCollisionPointEquiv :
    (L →ₐ[K] N) × (L →ₐ[K] N) ≃ AffineAlgebraPoint K (CollisionAlgebra K L) Ω :=
  let e := Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits Ω N
    (IsNormalClosure.splits (F := K) (K := L) (L := N))
  (Equiv.prodCongr e e).trans (collisionGeometricPointEquiv K L Ω)

theorem normalClosureCollisionPointEquiv_apply (ij : (L →ₐ[K] N) × (L →ₐ[K] N)) :
    normalClosureCollisionPointEquiv K L N Ω ij =
      collisionGeometricPointEquiv K L Ω
        ((IsScalarTower.toAlgHom K N Ω).comp ij.1, (IsScalarTower.toAlgHom K N Ω).comp ij.2) :=
  rfl

/-- A pair of sheets gives a diagonal point exactly when its sheets agree. -/
theorem normalClosureCollisionPointEquiv_diagonal_iff
    (ij : (L →ₐ[K] N) × (L →ₐ[K] N)) :
    (∃ x : AffineAlgebraPoint K L Ω,
        x ≫ collisionDiagonalPointMap K L = normalClosureCollisionPointEquiv K L N Ω ij) ↔
      ij.1 = ij.2 := by
  rw [normalClosureCollisionPointEquiv_apply, collisionGeometricPointEquiv_diagonal_iff]
  let e := Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits Ω N
    (IsNormalClosure.splits (F := K) (K := L) (L := N))
  exact e.injective.eq_iff

/-- The geometric action on the sheet set factors through the Galois
group of the normal closure. -/
theorem normalClosureCollisionPointEquiv_restrictNormal [Normal K N]
    (g : Ω ≃ₐ[K] Ω) (ij : (L →ₐ[K] N) × (L →ₐ[K] N)) :
    normalClosureCollisionPointEquiv K L N Ω
        ((AlgEquiv.restrictNormalHom N g).toAlgHom.comp ij.1,
          (AlgEquiv.restrictNormalHom N g).toAlgHom.comp ij.2) =
      affineAlgebraPointEquiv K Ω Ω g.toAlgHom ≫ normalClosureCollisionPointEquiv K L N Ω ij := by
  let e := IsScalarTower.toAlgHom K N Ω
  have restriction : e.comp (AlgEquiv.restrictNormalHom N g).toAlgHom = g.toAlgHom.comp e :=
    AlgHom.ext (fun x => g.restrictNormal_commutes N x)
  rw [normalClosureCollisionPointEquiv_apply, normalClosureCollisionPointEquiv_apply,
    ← collisionGeometricPointEquiv_postcomp]
  simp only [← AlgHom.comp_assoc]
  change collisionGeometricPointEquiv K L Ω
      ((e.comp (AlgEquiv.restrictNormalHom N g).toAlgHom).comp ij.1,
        (e.comp (AlgEquiv.restrictNormalHom N g).toAlgHom).comp ij.2) =
    collisionGeometricPointEquiv K L Ω
      ((g.toAlgHom.comp e).comp ij.1, (g.toAlgHom.comp e).comp ij.2)
  rw [restriction]

end NormalClosure

end

end HodgeConjecture
