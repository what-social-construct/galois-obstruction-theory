module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleSheafComparison
public import GaloisObstructionTheory.Hodge.SheafCohomology.PointFiberComparison
import all Mathlib.CategoryTheory.Functor.TypeValuedFlat

public section

/-!
# Stalks of the clopen projector

A point lying over one component has a cofinal family of neighborhoods
over that component. On each such neighborhood the corresponding
restriction has a retraction, which determines the projector on germs.
-/

set_option autoImplicit false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section Scheme

variable {S : Scheme.{u}} {R : Type u} [CommRing R]
  (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} R))

private theorem app_eq_of_comp_restriction_eq {U : S.Etale}
    {a b : F ⟶ F}
    (h : a ≫ toPushforwardLocalizedRestriction F U =
      b ≫ toPushforwardLocalizedRestriction F U) (Z : Over U) :
    a.hom.app (op Z.left) = b.hom.app (op Z.left) := by
  have hZ := congrArg
    (fun r : F ⟶ pushforwardLocalizedRestriction F U ↦ r.hom.app (op Z.left)) h
  let q : U ⨯ Z.left ⟶ Z.left := prod.snd
  let s : Z.left ⟶ U ⨯ Z.left := prod.lift Z.hom (𝟙 _)
  change a.hom.app (op Z.left) ≫ F.obj.map q.op =
    b.hom.app (op Z.left) ≫ F.obj.map q.op at hZ
  have hs : F.obj.map q.op ≫ F.obj.map s.op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp]
    simp [q, s]
  have hcomp := congrArg (fun m ↦ m ≫ F.obj.map s.op) hZ
  simpa only [Category.assoc, hs, Category.comp_id] using hcomp

variable (Φ : S.smallEtaleTopology.Point.{u})

private theorem stalk_hom_ext {U : S.Etale} (x : Φ.fiber.obj U)
    {a b : Φ.sheafFiber.obj F ⟶ Φ.sheafFiber.obj F}
    (h : ∀ (Z : Over U) (z : (Φ.over x).fiber.obj Z),
      Φ.toPresheafFiber Z.left z.val F.obj ≫ a =
        Φ.toPresheafFiber Z.left z.val F.obj ≫ b) :
    a = b := by
  apply (cancel_epi (localizedPresheafFiberIso Φ x F.obj).hom).mp
  apply (Φ.over x).presheafFiber_hom_ext
  intro Z z
  simpa only [toPresheafFiber_localizedPresheafFiberIso_hom_assoc] using h Z z

/-- Two sheaf endomorphisms whose restrictions agree induce the same
endomorphism at every point with a lift to the restricted site. -/
theorem etaleSheafFiberMap_eq_of_comp_restriction_eq {U : S.Etale}
    (x : Φ.fiber.obj U) {a b : F ⟶ F}
    (h : a ≫ toPushforwardLocalizedRestriction F U =
      b ≫ toPushforwardLocalizedRestriction F U) :
    Φ.sheafFiber.map a = Φ.sheafFiber.map b := by
  apply stalk_hom_ext F Φ x
  intro Z z
  change Φ.toPresheafFiber Z.left z.val F.obj ≫ Φ.presheafFiber.map a.hom =
    Φ.toPresheafFiber Z.left z.val F.obj ≫ Φ.presheafFiber.map b.hom
  simp only [GrothendieckTopology.Point.toPresheafFiber_naturality,
    app_eq_of_comp_restriction_eq F h Z]

/-- The zero endomorphism of a module sheaf induces zero on its stalk. -/
theorem etaleSheafFiberMap_zero : Φ.sheafFiber.map (0 : F ⟶ F) = 0 := by
  apply Φ.presheafFiber_hom_ext
  intro W x
  change Φ.toPresheafFiber W x F.obj ≫ Φ.presheafFiber.map (0 : F ⟶ F).hom =
    Φ.toPresheafFiber W x F.obj ≫ 0
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality]
  simp

end Scheme

namespace CollisionSchemeDecomposition

variable {X Y : Scheme.{u}} {f : X ⟶ Y} (D : CollisionSchemeDecomposition f)
  {R : Type u} [CommRing R]
  (F : Sheaf (Scheme.smallEtaleTopology (collisionSpace f)) (ModuleCat.{u} R))
  (Φ : (Scheme.smallEtaleTopology (collisionSpace f)).Point.{u})

/-- The projector acts as identity on the stalk at a point of the diagonal. -/
theorem etaleSheafProjector_stalk_diagonal (x : Φ.fiber.obj D.diagonalEtaleObject) :
    Φ.sheafFiber.map (D.etaleSheafProjector F) = 𝟙 _ := by
  rw [← Φ.sheafFiber.map_id F]
  exact
    etaleSheafFiberMap_eq_of_comp_restriction_eq F Φ x
      (a := D.etaleSheafProjector F) (b := 𝟙 F) (by
      simpa only [etaleSheafProjector, Category.id_comp] using
        sheafRestrictionProjector_fst F _ _ (D.etaleSheafSectionsProduct F))

/-- The projector acts as zero on the stalk at a point of the residual. -/
theorem etaleSheafProjector_stalk_offDiagonal (x : Φ.fiber.obj D.offDiagonalEtaleObject) :
    Φ.sheafFiber.map (D.etaleSheafProjector F) = 0 := by
  simpa only [etaleSheafFiberMap_zero] using
    etaleSheafFiberMap_eq_of_comp_restriction_eq F Φ x
      (a := D.etaleSheafProjector F) (b := 0) (by
      simpa only [etaleSheafProjector, zero_comp] using
        sheafRestrictionProjector_snd F _ _ (D.etaleSheafSectionsProduct F))

end CollisionSchemeDecomposition

end HodgeConjecture
