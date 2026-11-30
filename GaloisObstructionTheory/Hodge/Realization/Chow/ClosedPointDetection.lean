module

public import GaloisObstructionTheory.Hodge.Correspondence.OrbitPoints
public import GaloisObstructionTheory.Hodge.Cycles.FiniteEtaleCycleOperations
public import GaloisObstructionTheory.Hodge.Cycles.FinitePushforward
public import GaloisObstructionTheory.Hodge.Cycles.ZeroDimensionalChow

@[expose] public section

/-!
# Detecting a rational correspondence by closed-point intersections

On a finite étale scheme, intersecting a zero-cycle with a closed point
retains its coefficient there. Pushing this intersection to the base field
multiplies the coefficient by the residue degree. For a Galois splitting
field this degree is the size of the point's orbit of geometric sheets.
-/

set_option autoImplicit false

namespace HodgeConjecture.ZeroDimensionalChow

open AlgebraicGeometry CategoryTheory CollisionIdeals SchemeCycles

noncomputable section

universe u

variable {X Y : Scheme.{u}} [DiscreteTopology X] (f : X ⟶ Y) [IsFinite f]

/-- The coefficient of the image point after pushing forward the
intersection of a rational Chow class with a reduced point. -/
def pointIntersectionDegree (a : Chow X ℚ) (x : X) : ℚ :=
  finitePushforward f ℚ
    (cycleCoefficientProduct (chowEquivCycles X ℚ a)
      (fundamentalCycle ℚ (pointSupport X x))) (pointSupport Y (f.base x))

theorem pointIntersectionDegree_eq (a : Chow X ℚ) (x : X) :
    pointIntersectionDegree f a x =
      (f.residueDegree x : ℚ) * chowEquivCycles X ℚ a (pointSupport X x) := by
  classical
  let W := pointSupport X x
  let z := chowEquivCycles X ℚ a
  have h : cycleCoefficientProduct z (fundamentalCycle ℚ W) = Finsupp.single W (z W) := by
    ext V
    by_cases hV : W = V <;> simp [fundamentalCycle, hV]
  unfold pointIntersectionDegree
  rw [h, finitePushforward_single]
  simp [W, z, fundamentalCycle, nsmul_eq_mul, mul_comm]

/-- Positive residue degrees make the closed-point tests jointly injective. -/
theorem eq_iff_forall_pointIntersectionDegree_eq_zero
    (hdeg : ∀ x : X, 0 < f.residueDegree x) (a b : Chow X ℚ) :
    a = b ↔ ∀ x : X, pointIntersectionDegree f (a - b) x = 0 := by
  constructor
  · rintro rfl x
    simp [pointIntersectionDegree_eq]
  · intro h
    apply sub_eq_zero.mp
    apply (chowEquivCycles X ℚ).injective
    ext W
    have hW := h (ambientGenericPoint W)
    rw [pointIntersectionDegree_eq, pointSupport_ambientGenericPoint] at hW
    have hn : (f.residueDegree (ambientGenericPoint W) : ℚ) ≠ 0 := by
      exact_mod_cast (hdeg _).ne'
    simpa using (mul_eq_zero.mp hW).resolve_left hn

/-- In a Galois presentation every closed point has positive residue
degree, since its orbit of geometric points contains a representative. -/
theorem galois_residueDegree_pos
    (K N S : Type u) [Field K] [Field N] [Algebra K N] [Finite S]
    [FiniteDimensional K N] [IsGalois K N] [MulAction (N ≃ₐ[K] N) S]
    {A : Type u} [CommRing A] [Algebra K A]
    (e : A ≃ₐ[K] galoisEquivariantFunctions K N S) (p : PrimeSpectrum A) :
    0 < (Spec.map (CommRingCat.ofHom (algebraMap K A))).residueDegree p := by
  let q := galoisPrimeSpectrumOrbitEquiv K N S e p
  rw [galoisPrimeSpectrum_residueDegree_eq_card_orbit K N S e q.out p (Quotient.out_eq' q).symm]
  let : Nonempty (MulAction.orbit (N ≃ₐ[K] N) q.out) := ⟨⟨q.out, MulAction.mem_orbit_self _⟩⟩
  exact Nat.card_pos

end

end HodgeConjecture.ZeroDimensionalChow
