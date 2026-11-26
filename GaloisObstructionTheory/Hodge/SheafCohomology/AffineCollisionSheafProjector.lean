module

public import GaloisObstructionTheory.Hodge.Collision.EtaleDecomposition
public import GaloisObstructionTheory.Hodge.SheafCohomology.ClopenStalkProjector
public import GaloisObstructionTheory.Hodge.SheafCohomology.CollisionEtaleChart

@[expose] public section

/-!
# The clopen projector on the collision spectrum

The affine pullback comparison transports the diagonal and residual
inclusions to the spectrum of the tensor square. The resulting étale
sheaf projector keeps precisely the stalks on the diagonal.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

local notation "C" => CollisionAlgebra K L
local notation "CollisionSpec" => Spec (CommRingCat.of (CollisionAlgebra K L))

/-- Finite separability gives the relative diagonal and residual clopen decomposition. -/
def finiteSeparableCollisionEtaleDecomposition : CollisionSchemeDecomposition (affineCollisionMap K L) := by
  letI : Algebra.Etale K L := algebraEtale_of_finiteSeparable K L
  letI := affineCollisionMap_etale K L
  letI : IsSeparated (affineCollisionMap K L) := by
    unfold affineCollisionMap
    infer_instance
  exact separatedEtaleCollisionSchemeDecomposition (affineCollisionMap K L)

local notation "D" => finiteSeparableCollisionEtaleDecomposition K L
local notation "E" => affineSelfCollisionSpecIso K L

/-- The diagonal inclusion in the spectrum of the collision algebra. -/
def affineCollisionSpecDiagonalInclusion : Spec (CommRingCat.of L) ⟶ CollisionSpec :=
  (D).diagonalInclusion ≫ (E).hom

/-- The residual inclusion in the spectrum of the collision algebra. -/
def affineCollisionSpecResidualInclusion : (D).offDiagonal ⟶ CollisionSpec :=
  (D).offDiagonalInclusion ≫ (E).hom

local notation "i" => affineCollisionSpecDiagonalInclusion K L
local notation "j" => affineCollisionSpecResidualInclusion K L

instance : IsOpenImmersion i := by
  unfold affineCollisionSpecDiagonalInclusion
  infer_instance

instance : IsOpenImmersion j := by
  unfold affineCollisionSpecResidualInclusion
  infer_instance

/-- The transported diagonal inclusion is induced by multiplication. -/
theorem affineCollisionSpecDiagonalInclusion_eq : i = (collisionDiagonalPointMap K L).left := by
  change affineCollisionDiagonal K L ≫ (E).hom = (collisionDiagonalPointMap K L).left
  rw [← collisionDiagonalPointMap_relativeDiagonal K L, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem affineCollisionSpecRanges_isCompl : IsCompl (Set.range i) (Set.range j) := by
  let e : collisionSpace (affineCollisionMap K L) ≅ CollisionSpec := E
  change IsCompl (Set.range ((D).diagonalInclusion ≫ e.hom))
    (Set.range ((D).offDiagonalInclusion ≫ e.hom))
  simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have hl : Function.LeftInverse (⇑e.inv) (⇑e.hom) := by
    intro x
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  have hr : Function.RightInverse (⇑e.inv) (⇑e.hom) := by
    intro y
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  simp only [Set.image_eq_preimage_of_inverse hl hr]
  exact (D).isCompl_range_inclusions.preimage (⇑e.inv)

variable {R : Type u} [CommRing R]
  (F : Sheaf (Scheme.smallEtaleTopology (Spec (CommRingCat.of (CollisionAlgebra K L)))) (ModuleCat.{u} R))

local notation "sections" =>
  etaleSheafSectionsProductOfClopen (i) (j) (affineCollisionSpecRanges_isCompl K L) (R := R) F

/-- The actual clopen projector on the small étale site of the collision spectrum. -/
def affineCollisionEtaleSheafProjector : F ⟶ F := by
  exact sheafRestrictionProjector F (Scheme.Etale.mk (i)) (Scheme.Etale.mk (j)) (sections)

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
  (x : AffineAlgebraPoint K (CollisionAlgebra K L) Ω)

local notation "Φ[" z "]" =>
  Scheme.pointSmallEtale (Ω := Ω) (S := CollisionSpec)
    (Over.Hom.left (z : AffineAlgebraPoint K C Ω))
local notation "Fiber[" z "," Q "]" =>
  GrothendieckTopology.Point.sheafFiber (A := Q) (Φ[z])
local notation "Diagonal[" z "]" =>
  ∃ t : AffineAlgebraPoint K L Ω, t ≫ collisionDiagonalPointMap K L = z

/-- The projector acts by the identity on a geometric stalk on the diagonal. -/
theorem affineCollisionEtaleSheafProjector_stalk_diagonal (h : Diagonal[x]) :
    (Fiber[x, ModuleCat.{u} R]).map (affineCollisionEtaleSheafProjector K L F) = 𝟙 _ := by
  obtain ⟨t, ht⟩ := h
  have lift : (Φ[x]).fiber.obj (Scheme.Etale.mk (i)) := by
    change Over.mk x.left ⟶ Over.mk (i)
    refine Over.homMk t.left ?_
    rw [affineCollisionSpecDiagonalInclusion_eq]
    exact congrArg (fun q : AffineAlgebraPoint K C Ω ↦ q.left) ht
  rw [← (Fiber[x, ModuleCat.{u} R]).map_id F]
  exact
    etaleSheafFiberMap_eq_of_comp_restriction_eq F (Φ[x]) lift
      (a := affineCollisionEtaleSheafProjector K L F) (b := 𝟙 F) (by
      simpa only [affineCollisionEtaleSheafProjector, Category.id_comp] using
        sheafRestrictionProjector_fst F _ _ (sections))

/-- The projector acts by zero on a geometric stalk on the residual. -/
theorem affineCollisionEtaleSheafProjector_stalk_offDiagonal (h : ¬ Diagonal[x]) :
    (Fiber[x, ModuleCat.{u} R]).map (affineCollisionEtaleSheafProjector K L F) = 0 := by
  let s : Spec (CommRingCat.of Ω) ⟶ CollisionSpec := x.left
  have rangeSubset {A : Set CollisionSpec} (hA : s default ∈ A) : Set.range s ⊆ A := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z default]
    exact hA
  have hn : s default ∉ Set.range (i) := by
    intro hx
    let a := IsOpenImmersion.lift (i) x.left (rangeSubset hx)
    have ha : a ≫ (i) = x.left := IsOpenImmersion.lift_fac (i) x.left _
    have hiOver : (i) ≫ affineCollisionMap K C = affineCollisionMap K L := by
      rw [affineCollisionSpecDiagonalInclusion_eq]
      exact Over.w (collisionDiagonalPointMap K L)
    have haOver : a ≫ affineCollisionMap K L = affineCollisionMap K Ω := by
      rw [← hiOver, ← Category.assoc, ha]
      exact Over.w x
    apply h
    refine ⟨Over.homMk a haOver, ?_⟩
    apply Over.OverMorphism.ext
    change a ≫ (collisionDiagonalPointMap K L).left = x.left
    rwa [affineCollisionSpecDiagonalInclusion_eq] at ha
  have hj : s default ∈ Set.range (j) := by
    rw [← (affineCollisionSpecRanges_isCompl K L).compl_eq]
    exact hn
  have lift : (Φ[x]).fiber.obj (Scheme.Etale.mk (j)) := by
    change Over.mk x.left ⟶ Over.mk (j)
    exact Over.homMk (IsOpenImmersion.lift (j) x.left (rangeSubset hj))
      (IsOpenImmersion.lift_fac (j) x.left _)
  simpa only [etaleSheafFiberMap_zero] using
    etaleSheafFiberMap_eq_of_comp_restriction_eq F (Φ[x]) lift
      (a := affineCollisionEtaleSheafProjector K L F) (b := 0) (by
      simpa only [affineCollisionEtaleSheafProjector, zero_comp] using
        sheafRestrictionProjector_snd F _ _ (sections))

open Classical in
/-- Geometric stalks detect the diagonal by factorization through multiplication. -/
theorem affineCollisionEtaleSheafProjector_stalk :
    (Fiber[x, ModuleCat.{u} R]).map (affineCollisionEtaleSheafProjector K L F) =
      if Diagonal[x] then 𝟙 _ else 0 := by
  by_cases h : Diagonal[x]
  · simpa [h] using affineCollisionEtaleSheafProjector_stalk_diagonal K L F x h
  · simpa [h] using affineCollisionEtaleSheafProjector_stalk_offDiagonal K L F x h

end

end HodgeConjecture
