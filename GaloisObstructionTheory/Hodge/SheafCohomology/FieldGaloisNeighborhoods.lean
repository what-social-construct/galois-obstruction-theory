module

public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionEtaleChart
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-!
# Finite Galois neighborhoods of the geometric point of a field

Every pointed étale neighborhood over a field admits a refinement by the
spectrum of a finite Galois subextension of the algebraic closure.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CollisionIdeals Opposite

universe u v w

noncomputable section

/-- The image of an étale algebra in an algebraic normal extension lies in
a finite Galois intermediate field. -/
theorem exists_finiteGaloisFactorization {K Ω A : Type u} [Field K] [Field Ω]
    [Algebra K Ω] [Normal K Ω]
    [CommRing A] [Algebra K A] [Algebra.Etale K A] (a : A →ₐ[K] Ω) :
    ∃ (N : FiniteGaloisIntermediateField K Ω) (b : A →ₐ[K] N),
      N.toIntermediateField.val.comp b = a := by
  let E := a.range.toIntermediateField' a.range.isField_of_algebraic
  let b : A →ₐ[K] E := a.rangeRestrict
  have hb : Function.Surjective b := a.rangeRestrict_surjective
  have : Algebra.FiniteType K E := Algebra.FiniteType.of_surjective b hb
  have : Algebra.FormallyUnramified K E := Algebra.FormallyUnramified.of_surjective b hb
  have : FiniteDimensional K E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Algebra.IsSeparable K E := Algebra.FormallyUnramified.isSeparable K E
  let N : FiniteGaloisIntermediateField K Ω := ⟨IntermediateField.normalClosure K E Ω⟩
  let j : E →ₐ[K] N := IntermediateField.inclusion (IntermediateField.le_normalClosure E)
  exact ⟨N, j.comp b, AlgHom.ext fun _ ↦ rfl⟩

variable (K : Type u) [Field K]

local notation "Ω" => AlgebraicClosure K
local notation "S" => Spec (CommRingCat.of K)
local notation "Φ" => Scheme.pointSmallEtale (affineCollisionMap K (AlgebraicClosure K))

/-- A pointed étale neighborhood has a refinement by a finite Galois
extension with its inclusion in the algebraic closure as the lift. -/
theorem exists_finiteGaloisNeighborhood (W : (S).Etale) (w : (Φ).fiber.obj W) :
    ∃ (N : FiniteGaloisIntermediateField K Ω) (g : splittingFieldEtaleObject K N ⟶ W),
      (Φ).fiber.map g (collisionSplitChartPoint K N Ω) = w := by
  change (Over.mk (affineCollisionMap K Ω) ⟶ (Scheme.Etale.forget S).obj W) at w
  obtain ⟨A, j, _, hj, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := w.left (default : Spec (CommRingCat.of Ω))) (U := ⊤) (by simp)
  have hw : Set.range w.left ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    have hy : y = (default : Spec (CommRingCat.of Ω)) :=
      Subsingleton.elim (α := Spec (CommRingCat.of Ω)) _ _
    rw [hy]
    exact hj
  let v := IsOpenImmersion.lift j w.left hw
  have hv : v ≫ j = w.left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨i, hi⟩ := Spec.map_surjective (j ≫ W.hom)
  let : Algebra K A := i.hom.toAlgebra
  have hi' : affineCollisionMap K A = j ≫ W.hom := hi
  have he : Etale (affineCollisionMap K A) := by
    rw [hi']
    infer_instance
  have : Algebra.Etale K A := RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp he)
  let v' : AffineAlgebraPoint K A Ω := Over.homMk v (by
    change v ≫ affineCollisionMap K A = affineCollisionMap K Ω
    rw [hi', ← Category.assoc, hv]
    exact Over.w w)
  let b := (affineAlgebraPointEquiv K A Ω).symm v'
  obtain ⟨N, a, ha⟩ := exists_finiteGaloisFactorization b
  let a' := affineAlgebraPointEquiv K A N a
  let g : splittingFieldEtaleObject K N ⟶ W := MorphismProperty.Over.homMk (a'.left ≫ j) (by
    change (a'.left ≫ j) ≫ W.hom = affineCollisionMap K N
    rw [Category.assoc, ← hi']
    exact Over.w a')
  refine ⟨N, g, ?_⟩
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom N.toIntermediateField.val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j = w.left
  rw [← Spec.map_comp_assoc]
  have ha' : CommRingCat.ofHom a.toRingHom ≫
      CommRingCat.ofHom N.toIntermediateField.val.toRingHom = CommRingCat.ofHom b.toRingHom :=
    congrArg (fun c : A →ₐ[K] Ω ↦ CommRingCat.ofHom c.toRingHom) ha
  rw [ha']
  have hb : Spec.map (CommRingCat.ofHom b.toRingHom) = v :=
    congrArg (fun z : AffineAlgebraPoint K A Ω ↦ z.left)
      ((affineAlgebraPointEquiv K A Ω).apply_symm_apply v')
  rw [hb, hv]

/-- Every stalk germ is represented by a section on a finite Galois chart
with its canonical geometric point. -/
theorem toPresheafFiber_exists_finiteGaloisChart
    {D : Type w} [Category.{v} D] {FD : D → D → Type*} {CD : D → Type u}
    [∀ X Y : D, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory.{u} D FD]
    [HasColimitsOfSize.{u, u} D] [PreservesFilteredColimitsOfSize.{u, u} (forget D)]
    (P : (S).Etaleᵒᵖ ⥤ D) (m : ToType ((Φ).presheafFiber.obj P)) :
    ∃ (N : FiniteGaloisIntermediateField K Ω)
      (z : ToType (P.obj (op (splittingFieldEtaleObject K N)))),
      (Φ).toPresheafFiber (splittingFieldEtaleObject K N) (collisionSplitChartPoint K N Ω) P z = m := by
  obtain ⟨W, w, x, rfl⟩ := (Φ).toPresheafFiber_jointly_surjective m
  obtain ⟨N, g, hg⟩ := exists_finiteGaloisNeighborhood K W w
  refine ⟨N, P.map g.op x, ?_⟩
  simpa only [hg] using (Φ).toPresheafFiber_w_apply g (collisionSplitChartPoint K N Ω) P x

end

end HodgeConjecture
