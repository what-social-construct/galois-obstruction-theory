import HodgeDiagonal.Evaluation
import GaloisObstructionTheory.Hodge.Realization.Hodge.SquareZeroPoints

/-!
# Degree-zero Hodge classes of an unramified affine scheme

For a formally unramified algebra `C`, the zero-rank test `(C,0)` represents
the functor that sends a Hodge test `(B,M)` to the algebra maps `C → B ⊕ M`.
Additive Yoneda then identifies evaluation of an actual degree-zero Hodge
class at the identity point of `C` with a regular function in `C`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian New.Variety Function

namespace HodgeConjecture.HodgeDiagonal

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] (C : CommAlg k) [Algebra.FormallyUnramified k C]

/-- The identity point lifted to the ordinary Hodge test represents all
square-zero points of a formally unramified affine scheme. -/
theorem affineTestPoint_bijective (P : HodgeTest k) :
    Bijective (pointMap (Y := HodgeTest.sqZeroExt ⋙ reprBy C)
      (⟨ordinaryInclusion C⟩ : (HodgeTest.sqZeroExt ⋙ reprBy C).obj (ordinaryTest C)) P) := by
  let liftPoint (s : C ⟶ HodgeTest.sqZeroExt.obj P) : ordinaryTest C ⟶ P :=
    ⟨s ≫ P.baseProj, 0⟩
  apply bijective_iff_has_inverse.mpr
  refine ⟨fun s ↦ ⟨liftPoint s.down⟩, ?_, ?_⟩
  · intro f
    apply ULift.down_injective
    apply HodgeTest.hom_ext
    · rfl
    · intro i
      exact Fin.elim0 i
  · intro s
    apply ULift.down_injective
    apply CommAlgCat.hom_ext
    apply (squareZeroPointEquiv (C := C) P.baseAlg P.Index).injective
    rfl

/-- Additive Yoneda on the representing test. -/
private theorem affineHomEvaluation_bijective :
    Bijective fun f : HodgeTest.sqZeroExt ⋙ freeAb.obj (reprBy C) ⟶ hodgeCoeff ↦
      f.app (ordinaryTest C) (FreeAbelianGroup.of (⟨ordinaryInclusion C⟩ :
        (reprBy C).obj (HodgeTest.sqZeroExt.obj (ordinaryTest C)))) :=
  (projective_and_eval_bijective (Y := HodgeTest.sqZeroExt ⋙ reprBy C)
    hodgeCoeff (⟨ordinaryInclusion C⟩ :
      (HodgeTest.sqZeroExt ⋙ reprBy C).obj (ordinaryTest C))
    (affineTestPoint_bijective C)).2

private theorem ordinaryScalar_bijective (B : CommAlg k) : Bijective (ordinaryScalar B) := by
  apply bijective_iff_has_inverse.mpr
  refine ⟨fun b ↦ ⟨algebraMap B (ExteriorAlgebra B (Fin 0 → B)) b⟩, ?_, ?_⟩
  · exact fun y ↦ ULift.down_injective (algebraMap_ordinaryScalar y.down)
  · intro b
    exact ExteriorAlgebra.algebraMap_leftInverse _ b

/-- The actual degree-zero Hodge group of an unramified affine scheme is its
coordinate ring as an additive group. The forward map is ordinary evaluation
at the identity point. -/
def affineHodgeZeroEquiv : HodgeH (freeAb.obj (reprBy C)) 0 ≃+ C :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun ξ ↦ evaluate ξ (⟨𝟙 C⟩ : (reprBy C).obj C)) (by
      intro ξ η
      simp [evaluate, evaluateElement, ordinaryScalar, map_add]))
    (by
      change Bijective fun ξ : HodgeH (freeAb.obj (reprBy C)) 0 ↦
        ordinaryScalar C ((Ext.addEquiv₀ ξ).app (ordinaryTest C)
          (FreeAbelianGroup.of (⟨ordinaryInclusion C⟩ :
            (reprBy C).obj (HodgeTest.sqZeroExt.obj (ordinaryTest C)))))
      exact (ordinaryScalar_bijective C).comp
        ((affineHomEvaluation_bijective C).comp Ext.addEquiv₀.bijective))

/-- At any ordinary algebra point the class evaluates to the value of its regular function. -/
theorem evaluate_affine {B : CommAlg k} (ξ : HodgeH (freeAb.obj (reprBy C)) 0) (p : C ⟶ B) :
    evaluate ξ (⟨p⟩ : (reprBy C).obj B) = p (affineHodgeZeroEquiv C ξ) := by
  exact evaluate_natural ξ p (⟨𝟙 C⟩ : (reprBy C).obj C)

/-- Pullback of a Hodge class between unramified affine schemes acts on
the corresponding regular functions by the given algebra homomorphism. -/
theorem affineHodgeZeroEquiv_natural (D : CommAlg k) [Algebra.FormallyUnramified k D]
    (p : C ⟶ D) (ξ : HodgeH (freeAb.obj (reprBy C)) 0) :
    affineHodgeZeroEquiv D (HodgeH.map (freeAb.map (reprMap p)) ξ) =
      p (affineHodgeZeroEquiv C ξ) := by
  change evaluateElement (HodgeH.map (freeAb.map (reprMap p)) ξ)
      (FreeAbelianGroup.of (⟨𝟙 D⟩ : (reprBy D).obj D)) = _
  rw [evaluateElement_map, freeAb.map_of]
  exact evaluate_affine C ξ p

variable {X Y Z : CommAlg k ⥤ Type 1}

/-- Pullbacks attached to maps of point functors compose contravariantly. -/
theorem hodgeZero_pullback_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (ξ : HodgeH (freeAb.obj Z) 0) :
    HodgeH.map (freeAb.map f) (HodgeH.map (freeAb.map g) ξ) =
      HodgeH.map (freeAb.map (f ≫ g)) ξ := by
  change H.map _ _ 0 (H.map _ _ 0 _) = H.map _ _ 0 _
  rw [← H.map_comp, freeAb.map_comp, Functor.whiskerLeft_comp]

private theorem pullback_inverse (e : X ≅ Y) :
    LeftInverse (HodgeH.map (q := 0) (freeAb.map e.inv)) (HodgeH.map (freeAb.map e.hom)) := by
  intro x
  rw [hodgeZero_pullback_comp, e.inv_hom_id, freeAb.map_id]
  change H.map _ _ 0 x = x
  simp

/-- Degree-zero Hodge cohomology of any functor represented by a formally
unramified algebra is additively equivalent to that algebra. -/
def representedHodgeZeroEquiv (e : reprBy C ≅ Y) : HodgeH (freeAb.obj Y) 0 ≃+ C :=
  (AddEquiv.ofBijective (HodgeH.map (q := 0) (freeAb.map e.hom)).toAddMonoidHom
    (bijective_iff_has_inverse.mpr
      ⟨HodgeH.map (freeAb.map e.inv), pullback_inverse e, pullback_inverse e.symm⟩)).trans
    (affineHodgeZeroEquiv C)

/-- The equivalence evaluates the class at the representing universal point. -/
@[simp] theorem representedHodgeZeroEquiv_apply (e : reprBy C ≅ Y) (ξ : HodgeH (freeAb.obj Y) 0) :
    representedHodgeZeroEquiv C e ξ = evaluate ξ (e.hom.app C ⟨𝟙 C⟩) := by
  change evaluateElement (HodgeH.map (freeAb.map e.hom) ξ)
    (FreeAbelianGroup.of (⟨𝟙 C⟩ : (reprBy C).obj C)) = _
  rw [evaluateElement_map, freeAb.map_of]
  rfl

/-- Positive-degree absolute Hodge cohomology vanishes, since the free abelian
functor on the affine square-zero points is projective. -/
theorem affineHodge_succ_subsingleton (n : ℕ) :
    Subsingleton (HodgeH (freeAb.obj (reprBy C)) (n + 1)) := by
  letI : Projective (HodgeTest.sqZeroExt ⋙ freeAb.obj (reprBy C)) :=
    (projective_and_eval_bijective (Y := HodgeTest.sqZeroExt ⋙ reprBy C)
      hodgeCoeff (⟨ordinaryInclusion C⟩ :
        (HodgeTest.sqZeroExt ⋙ reprBy C).obj (ordinaryTest C))
      (affineTestPoint_bijective C)).1
  exact Ext.subsingleton_of_projective _ _ n

end HodgeConjecture.HodgeDiagonal
