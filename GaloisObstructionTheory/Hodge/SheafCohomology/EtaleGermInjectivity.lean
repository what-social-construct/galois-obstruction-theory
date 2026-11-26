module

public import GaloisObstructionTheory.Hodge.SheafCohomology.GaloisCoverDescent

public section

/-!
# Germs determine sections on one-point étale charts

If two sections have the same germ, they agree after restriction to a
pointed refinement. Over a one-point chart this refinement covers, so the
separatedness part of the sheaf condition gives equality.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory Opposite

universe u

variable {S : Scheme.{u}} {Ω R : Type u} [Field Ω] [IsSepClosed Ω] [Ring R]
  (q : Spec (CommRingCat.of Ω) ⟶ S)

/-- At a chosen geometric point of a one-point test scheme, the germ map
is injective for every module sheaf. -/
theorem etaleSections_germ_injective_of_subsingleton (W : S.Etale) [Subsingleton W.left]
    (w : (Scheme.pointSmallEtale q).fiber.obj W) (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} R)) :
    Function.Injective ((Scheme.pointSmallEtale q).toPresheafFiber W w F.obj) := by
  intro x y hxy
  obtain ⟨V, f, z, _, heq⟩ := ((Scheme.pointSmallEtale q).toPresheafFiber_eq_iff' W w x y).mp hxy
  let point : V.left := z.left (default : Spec (CommRingCat.of Ω))
  let U : PUnit.{1} → S.Etale := fun _ ↦ V
  let fs : ∀ i, U i ⟶ W := fun _ ↦ f
  have hcover : Sieve.generate (.singleton f) ∈ S.smallEtaleTopology W := by
    have hf : Sieve.ofArrows U fs ∈ S.smallEtaleTopology W := by
      rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      apply Set.eq_univ_of_forall
      intro z'
      exact Set.mem_iUnion.mpr ⟨PUnit.unit, point, Subsingleton.elim _ _⟩
    simpa only [Sieve.ofArrows, U, fs, Presieve.ofArrows_pUnit] using hf
  let P := F.obj ⋙ forget (ModuleCat.{u} R)
  have hP : Presieve.IsSheaf S.smallEtaleTopology P :=
    (isSheaf_iff_isSheaf_of_type _ P).mp
      (Presheaf.isSheaf_comp_of_isSheaf _ F.obj (forget (ModuleCat.{u} R)) F.property)
  exact (Presieve.isSeparatedFor_singleton.mp (hP.isSheafFor _ hcover).isSeparatedFor) heq

end HodgeConjecture
