module

public import GaloisObstructionTheory.Jacobian.General.Galois.EmbeddingOrbits
public import GaloisObstructionTheory.Jacobian.General.Galois.EvaluationEquivalence
public import GaloisObstructionTheory.Jacobian.General.Galois.OrbitEvaluation

public section

/-!
# The collision product over double cosets

For a marked embedding `ι : L →ₐ[K] N` into a finite Galois field, the
collision algebra is the product of the fixed fields of the stabilizers
of the pairs `(ι, g • ι)`. The identity double coset gives multiplication.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

open scoped TensorProduct CollisionIdeals

variable (K L N : Type*) [Field K] [Field L] [Field N] [Algebra K L] [Algebra K N]
variable (ι : L →ₐ[K] N)

local notation "G" => (N ≃ₐ[K] N)
local notation "Σ" => (L →ₐ[K] N)
local notation "H" => IntermediateField.fixingSubgroup (AlgHom.fieldRange ι)

/-- The double cosets of the subgroup fixing the marked field. -/
abbrev CollisionDoubleCosets := DoubleCoset.Quotient (H : Set G) (H : Set G)

local notation "Q" => CollisionDoubleCosets K L N ι
local notation "identityCoset" => DoubleCoset.mk H H (1 : G)

/-- Choose a representative in each double coset, using `1` in the identity class. -/
def collisionDoubleCosetRep (q : Q) : G := by
  classical
  exact if q = identityCoset then 1 else q.out

local notation "rep" => collisionDoubleCosetRep K L N ι

@[simp]
theorem collisionDoubleCosetRep_one : (rep) identityCoset = 1 := by
  classical
  simp [collisionDoubleCosetRep]

@[simp]
theorem collisionDoubleCosetRep_mk (q : Q) : DoubleCoset.mk H H ((rep) q) = q := by
  classical
  unfold collisionDoubleCosetRep
  split_ifs with h
  · exact h.symm
  · exact DoubleCoset.out_eq' q

/-- Fixed field of the stabilizer at the selected pair in the orbit. -/
def collisionDoubleCosetField (q : Q) : IntermediateField K N :=
  IntermediateField.fixedField (H ⊓ (H).map (MulAut.conj ((rep) q)).toMonoidHom)

local notation "factor" => collisionDoubleCosetField K L N ι

/-- The left sheet embeds the source into every coordinate field. -/
def collisionDoubleCosetFieldEmbedding (q : Q) : L →ₐ[K] (factor) q :=
  ι.codRestrict ((factor) q).toSubalgebra (fun a ↦ by
    change ι a ∈ IntermediateField.fixedField _
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    exact (IntermediateField.mem_fixingSubgroup_iff ι.fieldRange g).mp (Subgroup.mem_inf.mp hg).1
      (ι a) ⟨a, rfl⟩)

/-- Scalars on each factor act by the marked copy of `L`. -/
scoped instance collisionDoubleCosetFieldAlgebra (q : Q) : Algebra L ((factor) q) :=
  (collisionDoubleCosetFieldEmbedding K L N ι q).toRingHom.toAlgebra

private theorem collisionDoubleCosetReps_bijective [Normal K N] :
    Function.Bijective (fun q : Q ↦ Quotient.mk (MulAction.orbitRel G (Σ × Σ))
      (ι, (rep) q • ι)) := by
  have h : (galoisPairDoubleCosetEquiv K L N ι : Q → MulAction.orbitRel.Quotient G (Σ × Σ)) =
      fun q ↦ Quotient.mk (MulAction.orbitRel G (Σ × Σ)) (ι, (rep) q • ι) := by
    funext q
    simpa only [collisionDoubleCosetRep_mk] using
      galoisPairDoubleCosetEquiv_mk K L N ι ((rep) q)
  rw [← h]
  exact (galoisPairDoubleCosetEquiv K L N ι).bijective

variable [FiniteDimensional K N] [IsGalois K N]

/-- The identity factor is the marked copy of the source field. -/
@[simp]
theorem collisionDoubleCosetField_one : (factor) identityCoset = ι.fieldRange := by
  rw [collisionDoubleCosetField, collisionDoubleCosetRep_one, map_one]
  change IntermediateField.fixedField (H ⊓ (H).map (MonoidHom.id G)) = ι.fieldRange
  rw [Subgroup.map_id, inf_idem, IsGalois.fixedField_fixingSubgroup]

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

private def collisionDoubleCosetProductOverBase : L ⊗[K] L ≃ₐ[K] (Π q : Q, (factor) q) :=
  (galoisPairEvaluationEquiv K L N ι).trans <|
    galoisOrbitEvaluationEquiv K N (fun q : Q ↦ (ι, (rep) q • ι))
      (collisionDoubleCosetReps_bijective K L N ι)
      (fun q ↦ H ⊓ (H).map (MulAut.conj ((rep) q)).toMonoidHom)
      (fun q ↦ (galoisPairStabilizer_eq K L N ι ((rep) q)).symm)

private theorem collisionDoubleCosetProductOverBase_apply (z : L ⊗[K] L) (q : Q) :
    (collisionDoubleCosetProductOverBase K L N ι z q : N) =
      collisionPairEvaluation ι ((rep) q • ι) z := by
  rfl

/-- The full double-coset product, as an algebra over the left tensor factor. -/
def collisionDoubleCosetProductEquiv : L ⊗[K] L ≃ₐ[L] (Π q : Q, (factor) q) where
  __ := (collisionDoubleCosetProductOverBase K L N ι).toRingEquiv
  commutes' a := by
    funext q
    apply Subtype.ext
    change (collisionDoubleCosetProductOverBase K L N ι (a ⊗ₜ[K] (1 : L)) q : N) = ι a
    rw [collisionDoubleCosetProductOverBase_apply]
    simp

/-- A product coordinate is evaluation at the corresponding pair of sheets. -/
theorem collisionDoubleCosetProductEquiv_apply (z : L ⊗[K] L) (q : Q) :
    (collisionDoubleCosetProductEquiv K L N ι z q : N) =
      collisionPairEvaluation ι ((rep) q • ι) z :=
  collisionDoubleCosetProductOverBase_apply K L N ι z q

@[simp]
theorem collisionDoubleCosetProductEquiv_tmul (a b : L) (q : Q) :
    (collisionDoubleCosetProductEquiv K L N ι (a ⊗ₜ[K] b) q : N) =
      ι a * (rep) q (ι b) := by
  rw [collisionDoubleCosetProductEquiv_apply, collisionPairEvaluation_tmul]
  rfl

/-- The identity coordinate evaluates the diagonal through the marked embedding. -/
@[simp]
theorem collisionDoubleCosetProductEquiv_one (z : L ⊗[K] L) :
    (collisionDoubleCosetProductEquiv K L N ι z identityCoset : N) =
      ι (Algebra.TensorProduct.lmul' K z) := by
  rw [collisionDoubleCosetProductEquiv_apply, collisionDoubleCosetRep_one, one_smul]
  exact AlgHom.congr_fun (collisionPairEvaluation_diagonal ι) z

end

end CollisionIdeals
