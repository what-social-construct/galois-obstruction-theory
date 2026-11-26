module

public import GaloisObstructionTheory.Jacobian.General.Galois.EquivariantEvaluation
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

@[expose] public section

/-!
# Equivariant evaluation on orbit representatives

Values at orbit representatives determine an equivariant function. A
value extends along its orbit exactly when the stabilizer fixes it.
-/

set_option autoImplicit false

namespace CollisionIdeals

noncomputable section

variable (K N : Type*) [Field K] [Field N] [Algebra K N]
variable {S I : Type*} [MulAction (N ≃ₐ[K] N) S]

local notation "G" => (N ≃ₐ[K] N)
local notation "cls" => Quotient.mk (MulAction.orbitRel G S)

/-- Evaluate a family of equivariant values at one representative per orbit. -/
def galoisOrbitEvaluationEquiv (repr : I → S)
    (hrepr : Function.Bijective (fun i ↦ (cls) (repr i)))
    (H : I → Subgroup G) (hH : ∀ i, H i = MulAction.stabilizer G (repr i)) :
    galoisEquivariantFunctions K N S ≃ₐ[K] (Π i, IntermediateField.fixedField (H i)) := by
  let orbitEquiv := Equiv.ofBijective (fun i ↦ (cls) (repr i)) hrepr
  let index (s : S) := orbitEquiv.symm ((cls) s)
  have index_repr (i : I) : index (repr i) = i := orbitEquiv.symm_apply_apply i
  have index_smul (g : G) (s : S) : index (g • s) = index s :=
    congrArg orbitEquiv.symm MulAction.orbitRel.Quotient.quotient_smul_eq
  have exists_transport (s : S) : ∃ g : G, g • repr (index s) = s := by
    have eq_class : (cls) s = (cls) (repr (index s)) := (orbitEquiv.apply_symm_apply _).symm
    exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact eq_class))
  choose transport htransport using exists_transport
  let evaluate : galoisEquivariantFunctions K N S →ₐ[K] (Π i, IntermediateField.fixedField (H i)) :=
    { toFun := fun f i ↦ ⟨f.val (repr i), by
        rw [IntermediateField.mem_fixedField_iff]
        intro g hg
        have hg' : g ∈ MulAction.stabilizer G (repr i) := hH i ▸ hg
        have hfix := MulAction.mem_stabilizer_iff.mp hg'
        have equivariant := (mem_galoisEquivariantFunctions K N).mp f.property g (repr i)
        rw [hfix] at equivariant
        exact equivariant.symm⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  refine AlgEquiv.ofBijective evaluate ⟨?_, ?_⟩
  · intro f f' h
    apply Subtype.ext
    funext s
    have hf := (mem_galoisEquivariantFunctions K N).mp f.property (transport s) (repr (index s))
    have hf' := (mem_galoisEquivariantFunctions K N).mp f'.property (transport s) (repr (index s))
    rw [htransport s] at hf hf'
    rw [hf, hf']
    exact congrArg (transport s) (congrArg (fun v ↦ (v (index s) : N)) h)
  · intro values
    let value (i : I) : N := values i
    have fixed (i : I) (g : G) (hg : g • repr i = repr i) : g (value i) = value i := by
      have hg' : g ∈ H i := by rw [hH, MulAction.mem_stabilizer_iff]; exact hg
      exact (IntermediateField.mem_fixedField_iff _ _).mp (values i).property g hg'
    let f (s : S) : N := transport s (value (index s))
    refine ⟨⟨f, (mem_galoisEquivariantFunctions K N).mpr ?_⟩, ?_⟩
    · intro g s
      let t := g • s
      have hi : index t = index s := index_smul g s
      have hstab : ((transport t)⁻¹ * (g * transport s)) • repr (index s) = repr (index s) := by
        calc
          _ = (transport t)⁻¹ • t := by rw [mul_smul, mul_smul, htransport s]
          _ = repr (index s) := by
            rw [← hi, inv_smul_eq_iff]
            exact (htransport t).symm
      change transport t (value (index t)) = g (transport s (value (index s)))
      rw [hi]
      have h := congrArg (transport t) (fixed (index s) _ hstab)
      simpa only [AlgEquiv.mul_apply, AlgEquiv.coe_inv, AlgEquiv.apply_symm_apply] using h.symm
    · funext i
      apply Subtype.ext
      change transport (repr i) (value (index (repr i))) = value i
      rw [index_repr]
      exact fixed i _ (by simpa only [index_repr] using htransport (repr i))

@[simp]
theorem galoisOrbitEvaluationEquiv_apply (repr : I → S)
    (hrepr : Function.Bijective (fun i ↦ (cls) (repr i)))
    (H : I → Subgroup G) (hH : ∀ i, H i = MulAction.stabilizer G (repr i))
    (f : galoisEquivariantFunctions K N S) (i : I) :
    (galoisOrbitEvaluationEquiv K N repr hrepr H hH f i : N) = f.val (repr i) := by
  rfl

end

end CollisionIdeals
