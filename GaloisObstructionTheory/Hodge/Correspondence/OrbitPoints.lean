module

public import GaloisObstructionTheory.Jacobian.General.Galois.EvaluationEquivalence
public import GaloisObstructionTheory.Jacobian.General.Galois.OrbitEvaluation
public import Mathlib.RingTheory.Spectrum.Prime.Topology

public section

/-!
# Prime-spectrum points of a split Galois descent algebra

The prime spectrum of the equivariant function algebra is indexed by the
orbits of the evaluation labels. The point obtained by evaluation at a label
belongs to its orbit, independently of which representative computes the
associated fixed-field coordinate.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

open scoped TensorProduct

variable (K N S : Type*) [Field K] [Field N] [Algebra K N]
  [MulAction (N ≃ₐ[K] N) S]

local notation "G" => (N ≃ₐ[K] N)
local notation "Q" => MulAction.orbitRel.Quotient G S
local notation "orbitClass" => Quotient.mk (MulAction.orbitRel G S)
local notation "B" => galoisEquivariantFunctions K N S

/-- Evaluation of an equivariant function at a label. -/
def galoisEquivariantFunctionEval (s : S) : B →ₐ[K] N :=
  (Pi.evalAlgHom K (fun _ : S ↦ N) s).comp (B).val

private abbrev orbitField (q : Q) : IntermediateField K N :=
  IntermediateField.fixedField (MulAction.stabilizer G q.out)

local notation "F" => orbitField K N S

private def orbitFieldEquiv : B ≃ₐ[K] (∀ q : Q, F q) :=
  galoisOrbitEvaluationEquiv K N Quotient.out
    (by
      have h : (fun q : Q ↦ orbitClass q.out) = id :=
        funext fun q ↦ Quotient.out_eq' q
      rw [h]
      exact Function.bijective_id)
    (fun q : Q ↦ MulAction.stabilizer G q.out) (fun _ ↦ rfl)

variable [Finite S]

/-- The points of the spectrum of equivariant functions are the orbits. -/
def galoisEquivariantPrimeSpectrumOrbitEquiv : PrimeSpectrum B ≃ Q :=
  (PrimeSpectrum.comapEquiv (orbitFieldEquiv K N S).toRingEquiv).toEquiv.trans <|
    ((Equiv.sigmaUnique Q (fun q ↦ PrimeSpectrum (F q))).symm.trans
      (Equiv.ofBijective (PrimeSpectrum.sigmaToPi (fun q ↦ F q))
        (PrimeSpectrum.sigmaToPi_bijective _))).symm

private theorem galoisEquivariantPrimeSpectrumOrbitEquiv_symm_apply (q : Q) :
    (galoisEquivariantPrimeSpectrumOrbitEquiv K N S).symm q =
      PrimeSpectrum.comap
        ((Pi.evalRingHom (fun r : Q ↦ F r) q).comp (orbitFieldEquiv K N S).toRingEquiv.toRingHom)
        (⊥ : PrimeSpectrum (F q)) := rfl

/-- Evaluation on a label defines the point indexed by its orbit. -/
theorem galoisEquivariantPrimeSpectrumOrbitEquiv_comap (s : S) :
    galoisEquivariantPrimeSpectrumOrbitEquiv K N S
      (PrimeSpectrum.comap (galoisEquivariantFunctionEval K N S s).toRingHom
        (⊥ : PrimeSpectrum N)) = orbitClass s := by
  let q : Q := orbitClass s
  have hq : orbitClass s = orbitClass q.out := (Quotient.out_eq' q).symm
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact hq))
  apply (galoisEquivariantPrimeSpectrumOrbitEquiv K N S).symm.injective
  rw [Equiv.symm_apply_apply]
  change _ = (galoisEquivariantPrimeSpectrumOrbitEquiv K N S).symm q
  rw [galoisEquivariantPrimeSpectrumOrbitEquiv_symm_apply]
  refine PrimeSpectrum.ext (Ideal.ext fun f ↦ ?_)
  change f.val s ∈ (⊥ : Ideal N) ↔ (orbitFieldEquiv K N S f q) ∈ (⊥ : Ideal (F q))
  rw [Ideal.mem_bot, Ideal.mem_bot]
  have heval : (orbitFieldEquiv K N S f q : N) = f.val q.out := by
    unfold orbitFieldEquiv
    rw [galoisOrbitEvaluationEquiv_apply]
  have hvalue : f.val s = g (f.val q.out) := by
    calc
      f.val s = f.val (g • q.out) := congrArg f.val hg.symm
      _ = g (f.val q.out) := (mem_galoisEquivariantFunctions K N).mp f.property g q.out
  have hcoordinate : orbitFieldEquiv K N S f q = 0 ↔ f.val q.out = 0 := by
    rw [← heval]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  rw [hvalue, map_eq_zero_iff g g.injective, hcoordinate]

/-- All points of the equivariant function algebra are closed. -/
theorem galoisEquivariantPrimeSpectrum_isClosed_singleton (p : PrimeSpectrum B) :
    IsClosed ({p} : Set (PrimeSpectrum B)) := by
  obtain ⟨q, rfl⟩ := (galoisEquivariantPrimeSpectrumOrbitEquiv K N S).symm.surjective p
  rw [galoisEquivariantPrimeSpectrumOrbitEquiv_symm_apply]
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
  apply Ideal.comap_isMaximal_of_surjective
  let coordinate := Pi.evalRingHom (fun r : Q ↦ F r) q
  intro x
  obtain ⟨v, hv⟩ := coordinate.surjective x
  obtain ⟨f, hf⟩ := (orbitFieldEquiv K N S).surjective v
  refine ⟨f, ?_⟩
  change coordinate (orbitFieldEquiv K N S f) = x
  rw [hf, hv]

variable {A : Type*} [CommRing A] [Algebra K A]

/-- Transport the point classification through an equivariant evaluation equivalence. -/
def galoisPrimeSpectrumOrbitEquiv (e : A ≃ₐ[K] B) : PrimeSpectrum A ≃ Q :=
  (PrimeSpectrum.comapEquiv e.toRingEquiv).toEquiv.trans
    (galoisEquivariantPrimeSpectrumOrbitEquiv K N S)

/-- A labelled point of the descended affine scheme maps to its orbit. -/
theorem galoisPrimeSpectrumOrbitEquiv_comap
    (e : A ≃ₐ[K] B) (s : S) (evaluate : A →ₐ[K] N)
    (hevaluate : ∀ a : A, (e a).val s = evaluate a) :
    galoisPrimeSpectrumOrbitEquiv K N S e
      (PrimeSpectrum.comap evaluate.toRingHom (⊥ : PrimeSpectrum N)) = orbitClass s := by
  have h : evaluate.toRingHom =
      (galoisEquivariantFunctionEval K N S s).toRingHom.comp e.toRingEquiv.toRingHom :=
    RingHom.ext fun a ↦ (hevaluate a).symm
  rw [h, PrimeSpectrum.comap_comp_apply, ← galoisEquivariantPrimeSpectrumOrbitEquiv_comap K N S s]
  exact congrArg (galoisEquivariantPrimeSpectrumOrbitEquiv K N S)
    ((PrimeSpectrum.comapEquiv e.toRingEquiv).toEquiv.apply_symm_apply _)

/-- Every point of the descended affine scheme is closed. -/
theorem galoisPrimeSpectrum_isClosed_singleton (e : A ≃ₐ[K] B) (p : PrimeSpectrum A) :
    IsClosed ({p} : Set (PrimeSpectrum A)) := by
  let homeo := PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv
  have h : homeo ⁻¹' ({homeo p} : Set (PrimeSpectrum B)) = {p} := by
    ext q
    exact homeo.injective.eq_iff
  rw [← h]
  exact (galoisEquivariantPrimeSpectrum_isClosed_singleton K N S (homeo p)).preimage
    homeo.continuous

variable [FiniteDimensional K N] [IsGalois K N]

/-- The scalar-extension projection sends each split point to its orbit on the base. -/
theorem galoisPrimeSpectrumOrbitEquiv_comap_includeRight
    (evaluate : S → A →ₐ[K] N)
    (equivariant : ∀ (g : G) s a, evaluate (g • s) a = g (evaluate s a))
    (split : N ⊗[K] A ≃ₐ[N] (S → N))
    (split_tmul : ∀ (n : N) (a : A) (s : S), split (n ⊗ₜ[K] a) s = n * evaluate s a)
    (s : S) :
    galoisPrimeSpectrumOrbitEquiv K N S
      (galoisEquivariantEvaluationEquiv evaluate equivariant split split_tmul)
      (PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : A →ₐ[K] N ⊗[K] A).toRingHom
        (PrimeSpectrum.comap
          ((Pi.evalRingHom (fun _ : S ↦ N) s).comp split.toRingEquiv.toRingHom)
          (⊥ : PrimeSpectrum N))) = orbitClass s := by
  have h : ((Pi.evalRingHom (fun _ : S ↦ N) s).comp split.toRingEquiv.toRingHom).comp
      (Algebra.TensorProduct.includeRight : A →ₐ[K] N ⊗[K] A).toRingHom =
      (evaluate s).toRingHom := by
    apply RingHom.ext
    intro a
    change split ((1 : N) ⊗ₜ[K] a) s = evaluate s a
    rw [split_tmul, one_mul]
  rw [← PrimeSpectrum.comap_comp_apply, h]
  exact galoisPrimeSpectrumOrbitEquiv_comap K N S _ s (evaluate s) (fun _ ↦ rfl)

end

end CollisionIdeals
