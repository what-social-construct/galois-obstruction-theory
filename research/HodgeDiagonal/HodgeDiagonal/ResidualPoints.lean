import HodgeDiagonal.CollisionPoints
import GaloisObstructionTheory.Hodge.Collision.ResidualPointCriterion

/-!
# The open complement as a represented functor

The field-test definition of the omitted open agrees, over every test
algebra, with the functor represented by the residual quotient.
-/

noncomputable section

open CategoryTheory New.Variety
open scoped MonoidalCategory

namespace HodgeConjecture.HodgeDiagonal

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

local notation "X" => fieldPoints K L
local notation "C" => CollisionAlgebra K L
local notation "Cₖ" => CommAlgCat.of K (CollisionAlgebra K L)
local notation "I" => collisionOffDiagonalIdeal K L
local notation "Rₖ" => CommAlgCat.of K (C ⧸ I)
local notation "q" => (Ideal.Quotient.mkₐ K I)
local notation "eΔ" => finiteSeparableDiagonalIdempotent K L

/-- The omitted open tests exactly the vanishing of the diagonal idempotent,
including at points with values in a disconnected algebra. -/
theorem mem_offDiagonal_iff_selector {B : CommAlg K} (p : (X ⊗ X).obj B) :
    p ∈ (offDiagonal X).obj B ↔
      CollisionIdeals.collisionPairEvaluation p.1.down.hom p.2.down.hom eΔ = 0 := by
  rw [pairEvaluation_zero_iff_fieldwise_ne]
  constructor
  · intro h F _ _ f hij
    apply h (CommAlgCat.of K F) (CommAlgCat.ofHom f) (Field.toIsField F)
    exact congrArg (fun g : L →ₐ[K] F ↦ (⟨CommAlgCat.ofHom g⟩ : (X).obj (CommAlgCat.of K F))) hij
  · intro h F f hF heq
    let : Field F := hF.toField
    apply h F f.hom
    exact congrArg (fun z : (X).obj F ↦ z.down.hom) heq

/-- The residual quotient at its identity point. -/
def residualUniversalPoint : (offDiagonal X).toFunctor.obj Rₖ :=
  ⟨(X ⊗ X).map (CommAlgCat.ofHom q) (universalCollisionPair K L), by
    apply (mem_offDiagonal_iff_selector K L _).mpr
    have he := (collisionPairEvaluationEquiv K L Rₖ).apply_symm_apply q
    exact (DFunLike.congr_fun he eΔ).trans
      (congrArg Prod.snd (finiteSeparableCollisionProductEquiv_diagonalIdempotent K L))⟩

/-- Every residual point factors uniquely through the residual quotient. -/
theorem residualUniversalPoint_bijective (B : CommAlg K) :
    Function.Bijective ((pointMap (residualUniversalPoint K L)).app B) := by
  constructor
  · rintro ⟨f⟩ ⟨g⟩ h
    apply ULift.ext
    apply CommAlgCat.hom_ext
    ext r
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hy := congrArg (fun v : (offDiagonal X).toFunctor.obj B ↦
      (collisionPointsIso K L).inv.app B v.val) h
    have natural (u : Rₖ ⟶ B) :
        (collisionPointsIso K L).inv.app B
          (((pointMap (residualUniversalPoint K L)).app B ⟨u⟩).val) =
          (⟨(CommAlgCat.ofHom q) ≫ u⟩ : (reprBy Cₖ).obj B) := by
      exact congrArg (fun m : C →ₐ[K] B ↦ (⟨CommAlgCat.ofHom m⟩ : (reprBy Cₖ).obj B))
        ((collisionPairEvaluationEquiv K L B).apply_symm_apply (u.hom.comp q))
    exact congrArg (fun a : (reprBy Cₖ).obj B ↦ a.down.hom z)
      (((natural f).symm.trans hy).trans (natural g))
  · intro y
    obtain ⟨g, hg⟩ := (residual_factor_iff K L _).mpr ((mem_offDiagonal_iff_selector K L y.val).mp y.property)
    refine ⟨⟨CommAlgCat.ofHom g⟩, Subtype.ext ?_⟩
    change (X ⊗ X).map (CommAlgCat.ofHom g) ((X ⊗ X).map (CommAlgCat.ofHom q)
      (universalCollisionPair K L)) = y.val
    rw [← Functor.map_comp_apply]
    change (X ⊗ X).map (CommAlgCat.ofHom (g.comp q)) _ = y.val
    rw [hg]
    exact map_universalCollisionPair K L y.val.1.down.hom y.val.2.down.hom

/-- The residual quotient represents the open subfunctor used to define support. -/
def residualPointsIso : reprBy Rₖ ≅ (offDiagonal X).toFunctor :=
  NatIso.ofComponents (fun B ↦ (Equiv.ofBijective _ (residualUniversalPoint_bijective K L B)).toIso)
    (fun f ↦ (pointMap (residualUniversalPoint K L)).naturality f)

end HodgeConjecture.HodgeDiagonal
