import HodgeDiagonal.FieldAtlas
import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionGeometricPoints

/-!
# The universal pair of sheets

For the functor represented by a field extension, a point of its square is
a pair of algebra maps. Restriction along the tensor-factor inclusions
identifies this square with the functor represented by the collision algebra.
-/

noncomputable section

open CategoryTheory New.Variety
open scoped MonoidalCategory

namespace HodgeConjecture.HodgeDiagonal

set_option backward.isDefEq.respectTransparency false

variable (K L : Type) [Field K] [Field L] [Algebra K L]

local notation "X" => fieldPoints K L
local notation "C" => CollisionAlgebra K L
local notation "Cₖ" => CommAlgCat.of K (CollisionAlgebra K L)

/-- A pair of algebra maps into the same test algebra is a point of the collision space. -/
def collisionPairPoint {B : CommAlg K} (i j : L →ₐ[K] B) : (X ⊗ X).obj B :=
  (⟨CommAlgCat.ofHom i⟩, ⟨CommAlgCat.ofHom j⟩)

/-- The two tensor-factor inclusions form the universal pair of sheets. -/
def universalCollisionPair : (X ⊗ X).obj Cₖ :=
  collisionPairPoint K L (B := Cₖ) Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight

theorem map_universalCollisionPair {B : CommAlg K} (i j : L →ₐ[K] B) :
    (X ⊗ X).map (CommAlgCat.ofHom (CollisionIdeals.collisionPairEvaluation i j))
      (universalCollisionPair K L) = collisionPairPoint K L (B := B) i j := by
  apply Prod.ext
  · exact congrArg (fun f : L →ₐ[K] B ↦ (⟨CommAlgCat.ofHom f⟩ : (X).obj B))
      (Algebra.TensorProduct.productMap_left i j)
  · exact congrArg (fun f : L →ₐ[K] B ↦ (⟨CommAlgCat.ofHom f⟩ : (X).obj B))
      (Algebra.TensorProduct.productMap_right i j)

/-- The collision algebra represents the square of the functor represented by the field. -/
def collisionPointsIso : reprBy Cₖ ≅ X ⊗ X :=
  NatIso.ofComponents (fun B ↦ Equiv.toIso {
    toFun := fun p ↦ (X ⊗ X).map p.down (universalCollisionPair K L)
    invFun := fun p ↦ ⟨CommAlgCat.ofHom (CollisionIdeals.collisionPairEvaluation
      p.1.down.hom p.2.down.hom)⟩
    left_inv := fun p ↦ congrArg (fun f : C →ₐ[K] B ↦ (⟨CommAlgCat.ofHom f⟩ : (reprBy Cₖ).obj B))
      ((collisionPairEvaluationEquiv K L B).apply_symm_apply p.down.hom)
    right_inv := fun p ↦ map_universalCollisionPair K L (B := B) p.1.down.hom p.2.down.hom
  }) (fun f ↦ (pointMap (Y := X ⊗ X) (universalCollisionPair K L)).naturality f)

/-- Evaluation of the representing isomorphism at an algebra map. -/
theorem collisionPointsIso_hom_app {B : CommAlg K} (f : Cₖ ⟶ B) :
    (collisionPointsIso K L).hom.app B ⟨f⟩ =
      (X ⊗ X).map f (universalCollisionPair K L) := rfl

end HodgeConjecture.HodgeDiagonal
