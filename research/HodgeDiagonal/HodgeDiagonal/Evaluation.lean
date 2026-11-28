import GaloisObstructionTheory.Hodge.Realization.Hodge.EmptySymbol
import Lib.Cohomology.Hodge.Site

/-!
# Evaluation of degree-zero Hodge classes on ordinary algebra points

Evaluate an Ext⁰ class as a natural transformation on the test with zero tangent
module. The scalar projection of its exterior algebra takes the result back to
the coordinate algebra. This construction also evaluates a class with supports
by first taking the relative generator of the point.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian New.Variety

namespace HodgeConjecture.HodgeDiagonal

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {B B' : CommAlg k}

/-- The Hodge test of an ordinary algebra, with zero tangent module. -/
abbrev ordinaryTest (B : CommAlg k) : HodgeTest k :=
  (HodgeTest.withIndex (k := k) (Fin 0)).obj B

/-- Read an ordinary point as a point of the test's square-zero extension. -/
def ordinaryInclusion (B : CommAlg k) : B ⟶ HodgeTest.sqZeroExt.obj (ordinaryTest B) :=
  CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k B (Fin 0 → B))

theorem ordinaryInclusion_natural (f : B ⟶ B') :
    f ≫ ordinaryInclusion B' = ordinaryInclusion B ≫
      HodgeTest.sqZeroExt.map ((HodgeTest.withIndex (Fin 0)).map f) := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  exact TrivSqZeroExt.ext rfl (Subsingleton.elim _ _)

/-- Project the exterior algebra of a zero-rank test onto its scalar component. -/
def ordinaryScalar (B : CommAlg k) (a : hodgeCoeff.obj (ordinaryTest B)) : B :=
  ExteriorAlgebra.algebraMapInv a.down

theorem ordinaryScalar_map (f : B ⟶ B') (a : hodgeCoeff.obj (ordinaryTest B)) :
    ordinaryScalar B' (hodgeCoeff.map ((HodgeTest.withIndex (Fin 0)).map f) a) =
      f (ordinaryScalar B a) := by
  obtain ⟨a⟩ := a
  change ExteriorAlgebra.algebraMapInv
    (exteriorMap (((HodgeTest.withIndex (Fin 0)).map f).2) a) = f (ExteriorAlgebra.algebraMapInv a)
  apply ordinaryScalar_map_of_algebraMap f.hom.toRingHom
  intro r
  simp [Algebra.algebraMap_eq_smul_one, exteriorMap_smul]

variable {N N' : AbFunctor (CommAlg k)} {X X' : CommAlg k ⥤ Type 1}

/-- Evaluate a degree-zero Ext class at an element of its source on an ordinary test. -/
def evaluateElement (ξ : HodgeH N 0) (z : N.obj B) : B :=
  ordinaryScalar B ((Ext.addEquiv₀ ξ).app (ordinaryTest B) (N.map (ordinaryInclusion B) z))

theorem evaluateElement_map (ξ : HodgeH N 0) (α : N' ⟶ N) (z : N'.obj B) :
    evaluateElement (HodgeH.map α ξ) z = evaluateElement ξ (α.app B z) := by
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective ξ
  change evaluateElement ((Ext.mk₀ (Functor.whiskerLeft HodgeTest.sqZeroExt α)).comp
    (Ext.mk₀ g) (zero_add 0)) z = _
  rw [Ext.mk₀_comp_mk₀]
  simp only [evaluateElement, ← Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]
  exact congrArg (fun t ↦ ordinaryScalar B (g.app (ordinaryTest B) t))
    (NatTrans.naturality_apply α (ordinaryInclusion B) z)

theorem evaluateElement_natural (ξ : HodgeH N 0) (f : B ⟶ B') (z : N.obj B) :
    evaluateElement ξ (N.map f z) = f (evaluateElement ξ z) := by
  let g := Ext.addEquiv₀ ξ
  let t := (HodgeTest.withIndex (k := k) (Fin 0)).map f
  unfold evaluateElement
  rw [← ordinaryScalar_map f]
  apply congrArg (ordinaryScalar B')
  have hz : N.map (ordinaryInclusion B') (N.map f z) =
      N.map (HodgeTest.sqZeroExt.map t) (N.map (ordinaryInclusion B) z) := by
    simpa only [N.map_comp, ConcreteCategory.comp_apply] using
      congrArg (fun u ↦ N.map u z) (ordinaryInclusion_natural f)
  change g.app _ (N.map _ (N.map f z)) = _
  rw [hz]
  exact NatTrans.naturality_apply g t (N.map (ordinaryInclusion B) z)

/-- Scalar evaluation of an absolute Hodge class at an ordinary point. -/
def evaluate (ξ : HodgeH (freeAb.obj X) 0) (p : X.obj B) : B :=
  evaluateElement ξ (FreeAbelianGroup.of p)

/-- Scalar evaluation of a supported class via the relative generator. -/
def evaluateRelative {U : Subfunctor X} (δ : HodgeH (relFreeAb U) 0) (p : X.obj B) : B :=
  evaluateElement δ (relFreeAb.mk U p)

/-- Forgetting support commutes with evaluation at a point. -/
theorem evaluate_forget {U : Subfunctor X} (δ : HodgeH (relFreeAb U) 0) (p : X.obj B) :
    evaluate (HodgeH.map (relFreeAb.π U) δ) p = evaluateRelative δ p :=
  evaluateElement_map δ (relFreeAb.π U) (FreeAbelianGroup.of p)

theorem evaluate_natural (ξ : HodgeH (freeAb.obj X) 0) (f : B ⟶ B') (p : X.obj B) :
    evaluate ξ (X.map f p) = f (evaluate ξ p) := by
  exact evaluateElement_natural ξ f (FreeAbelianGroup.of p)

theorem evaluateRelative_natural {U : Subfunctor X} (δ : HodgeH (relFreeAb U) 0)
    (f : B ⟶ B') (p : X.obj B) :
    evaluateRelative δ (X.map f p) = f (evaluateRelative δ p) := by
  simpa only [← evaluate_forget] using evaluate_natural (HodgeH.map (relFreeAb.π U) δ) f p

/-- The relative generator of a point of the omitted open is zero. -/
theorem evaluateRelative_eq_zero_of_mem {U : Subfunctor X} (δ : HodgeH (relFreeAb U) 0)
    (p : X.obj B) (hp : p ∈ U.obj B) : evaluateRelative δ p = 0 := by
  simp [evaluateRelative, relFreeAb.mk_eq_zero hp, evaluateElement, ordinaryScalar]

end HodgeConjecture.HodgeDiagonal
