module

public import GaloisObstructionTheory.Hodge.Collision.ResidueComplexReassembly
public import GaloisObstructionTheory.Hodge.Realization.Chow.ResiduePerfectK0
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Data.Finset.Order
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

@[expose] public section

/-!
# Reassembly of bounded complexes over residue fields

The spectrum of an Artinian ring is finite, so the union of the degree bounds
of a residue-field family bounds its product. For a reduced Artinian ring the
residue fields are the factors of the coordinate algebra, and restriction
of scalars preserves finite generation on each factor. Semisimplicity of the
coordinate ring gives projectivity of every term of the product.
-/

set_option autoImplicit false

namespace HodgeConjecture.ResidueComplexReassembly

open AlgebraicGeometry

noncomputable section

universe u

variable (A : Type u) [CommRing A] [IsArtinianRing A]

local notation "Y" => Spec (CommRingCat.of A)

attribute [local instance] affineResidueAlgebra

variable (F : ResiduePerfectK0.Family (fun x : Spec (CommRingCat.of A) ↦
  ↥((Spec (CommRingCat.of A)).residueField x)))

/-- The union of the finite degree bounds supplied by the complexes at all points. -/
def productDegrees : Finset ℤ := by
  classical
  letI : Fintype Y := Fintype.ofFinite (PrimeSpectrum A)
  exact Finset.univ.biUnion fun x : Y ↦ (F x).degrees

theorem mem_productDegrees {i : ℤ} :
    i ∈ productDegrees A F ↔ ∃ x : Y, i ∈ (F x).degrees := by
  classical
  let : Fintype Y := Fintype.ofFinite (PrimeSpectrum A)
  simp only [productDegrees, Finset.mem_biUnion, Finset.mem_univ, true_and]

/-- Outside the common bound every coordinate is zero, hence so is the product term. -/
theorem product_zeroOutside (i : ℤ) (hi : i ∉ productDegrees A F) :
    Subsingleton ((product A (fun x ↦ (F x).complex)).X i) := by
  constructor
  intro v w
  funext x
  exact ((F x).zeroOutside i (fun h ↦ hi ((mem_productDegrees A F).mpr ⟨x, h⟩))).elim _ _

variable [_root_.IsReduced A]

private theorem finite_restrictResidue (x : Y) (M : ModuleCat.{u} ((Y).residueField x))
    [Module.Finite ((Y).residueField x) M] :
    Module.Finite A ((ModuleCat.restrictScalars (algebraMap A ↥((Y).residueField x))).obj M) := by
  let : Module A M := Module.compHom M (algebraMap A ((Y).residueField x))
  let : IsScalarTower A ((Y).residueField x) M :=
    IsScalarTower.of_algebraMap_smul (R := A) (A := ↥((Y).residueField x)) (M := ↥M) fun _ _ ↦ rfl
  let : Module.Finite A ((y : Y) → (Y).residueField y) :=
    Module.Finite.equiv (artinianResidueProductAlgEquiv A A).toLinearEquiv
  let : Module.Finite A ((Y).residueField x) :=
    Module.Finite.of_pi (fun y : Y ↦ ↥((Y).residueField y)) x
  exact Module.Finite.trans (R := A) ((Y).residueField x) M

/-- A finite product of finite-dimensional residue-field terms is finite over the ring. -/
theorem product_termFinite (i : ℤ) :
    Module.Finite A ((product A (fun x ↦ (F x).complex)).X i) := by
  let : Finite Y := inferInstanceAs (Finite (PrimeSpectrum A))
  let V (x : Y) := (ModuleCat.restrictScalars (algebraMap A ↥((Y).residueField x))).obj
    ((F x).complex.X i)
  let : ∀ x, Module.Finite A (V x) := fun x ↦ by
    let := (F x).termFinite i
    exact finite_restrictResidue A x ((F x).complex.X i)
  exact Module.Finite.pi (R := A) (M := fun x ↦ ↥(V x))

/-- Each term of the bounded representative is projective over the reduced Artinian ring. -/
theorem product_termProjective (i : ℤ) :
    Module.Projective A ((product A (fun x ↦ (F x).complex)).X i) := by
  let := IsArtinianRing.isSemisimpleRing_of_isReduced A
  exact Module.projective_of_isSemisimpleRing A _

/-- Each reassembled term admits a section and a retraction through a finite free module. -/
theorem product_termFiniteFreeRetract (j : ℤ) :
    let M := (product A (fun x ↦ (F x).complex)).X j
    ∃ (n : ℕ) (i : M →ₗ[A] (Fin n → A)) (p : (Fin n → A) →ₗ[A] M),
      p.comp i = LinearMap.id := by
  let := product_termFinite A F j
  let := product_termProjective A F j
  obtain ⟨n, p, i, _, _, h⟩ := Module.Finite.exists_comp_eq_id_of_projective A
    ((product A (fun x ↦ (F x).complex)).X j)
  exact ⟨n, i, p, h⟩

/-- The reassembled complex has strict lower and upper bounds and finite projective terms. -/
theorem product_strict_bounds_finite_projective :
    let Q := product A (fun x ↦ (F x).complex)
    ∃ a b : ℤ, Q.IsStrictlyGE a ∧ Q.IsStrictlyLE b ∧
      (∀ i : ℤ, Module.Finite A (Q.X i)) ∧ (∀ i : ℤ, Module.Projective A (Q.X i)) := by
  let Q := product A (fun x ↦ (F x).complex)
  obtain ⟨a, ha⟩ := (productDegrees A F).exists_ge
  obtain ⟨b, hb⟩ := (productDegrees A F).exists_le
  refine ⟨a, b, ?_, ?_, product_termFinite A F, product_termProjective A F⟩
  · exact (Q.isStrictlyGE_iff a).mpr fun i hi ↦ ModuleCat.isZero_iff_subsingleton.mpr
      (product_zeroOutside A F i fun h ↦ hi.not_ge (ha i h))
  · exact (Q.isStrictlyLE_iff b).mpr fun i hi ↦ ModuleCat.isZero_iff_subsingleton.mpr
      (product_zeroOutside A F i fun h ↦ hi.not_ge (hb i h))

end

end HodgeConjecture.ResidueComplexReassembly
