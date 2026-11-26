module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleCohomologyComparison
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleStalkInvariants
public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
import all GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleStalkRepresentation

public section

/-!
# Étale and continuous cohomology in degree zero

Étale cohomology of the field in degree zero identifies with global
sections. Their geometric germs are exactly the absolute Galois
invariants, which compute the degree-zero continuous cohomology.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

section Evaluation

open TopRep ContinuousCohomology

variable {k G : Type u} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem continuousZeroIso_pi_apply (V : TopRep.{u} k G)
    (z : (homogeneousCochains V).cycles 0) :
    ((zeroIso V).hom (π V 0 z)).val = ((homogeneousCochains V).iCycles 0 z).val (1 : G) := by
  let C := homogeneousCochains V
  let e := cocycles₀Iso V
  have hι : e.hom ≫ TopModuleCat.kerι (C.d 0 1) = C.iCycles 0 := by
    have h := KernelFork.mapOfIsLimit_ι (KernelFork.ofι (C.iCycles 0) (C.iCycles_d 0 1))
      (TopModuleCat.isLimitKer (C.d 0 1)) (𝟙 (Arrow.mk (C.d 0 1)))
    change e.hom ≫ TopModuleCat.kerι (C.d 0 1) = C.iCycles 0 ≫ 𝟙 _ at h
    exact h.trans (Category.comp_id (C.iCycles 0))
  have hπ : π V 0 ≫ (zeroIso V).hom = e.hom ≫ (TopModuleCat.ofIso (d₀kerIso V)).hom := by
    change (homogeneousCochains V).isoHomologyπ₀.hom ≫ (zeroIso V).hom = _
    simp only [zeroIso, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
    rfl
  have he := congrArg (fun x : V.ρ.invariants ↦ x.val) (ConcreteCategory.congr_hom hπ z)
  exact he.trans (congrArg (fun x : C.X 0 ↦ x.val (1 : G)) (ConcreteCategory.congr_hom hι z))

/-- The degree-zero continuous cohomology comparison commutes with
continuous equivariant maps of coefficients. -/
theorem continuousCohomologyZeroIso_naturality {V W : TopRep.{u} k G} (f : V ⟶ W) :
    ContinuousCohomology.map (ContinuousMonoidHom.id G) (X := V) (Y := W) f 0 ≫
        (zeroIso W).hom = (zeroIso V).hom ≫ (invariantsFunctor k G).map f := by
  let φ := ContinuousMonoidHom.id G
  apply (cancel_epi (π V 0)).mp
  rw [ContinuousCohomology.π_map_assoc]
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  change ((zeroIso W).hom (π W 0 (cocyclesMap φ f 0 z))).val =
    f (((zeroIso V).hom (π V 0 z)).val)
  rw [continuousZeroIso_pi_apply, continuousZeroIso_pi_apply]
  have hc := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φ f) 0) z
  change (homogeneousCochains W).iCycles 0 (cocyclesMap φ f 0 z) =
    (cochainsMap φ f).f 0 ((homogeneousCochains V).iCycles 0 z) at hc
  rw [hc]
  rfl

end Evaluation

variable (K R : Type u) [Field K] [CommRing R] [TopologicalSpace R] [DiscreteTopology R]

local notation "S" => Spec (CommRingCat.of K)
local notation "J" => Scheme.smallEtaleTopology (Spec (CommRingCat.of K))

variable (F : Sheaf (Scheme.smallEtaleTopology (Spec (CommRingCat.of K))) (ModuleCat.{u} R))

/-- The linear invariant submodule carries the same fixed germs as the
invariant submodule of the discrete topological representation. -/
def fieldEtaleStalkInvariantsEquivTopRep :
    (fieldEtaleStalkRepresentation K R F).invariants ≃ₗ[R]
      (fieldEtaleStalkTopRepObj K R F).ρ.invariants := by
  have h (v : fieldEtaleStalkTopRepObj K R F) :
      v ∈ (fieldEtaleStalkRepresentation K R F).invariants ↔
        v ∈ (fieldEtaleStalkTopRepObj K R F).ρ.invariants := by
    refine (Representation.mem_invariants _ _).trans ?_
    refine Iff.trans ?_ (ContRepresentation.mem_invariants v).symm
    exact forall_congr' fun σ ↦ iff_of_eq (congrArg (fun a ↦ a = v)
      (fieldEtaleStalkTopRepObj_action K R F σ v).symm)
  exact LinearEquiv.ofEq _ _ (Submodule.ext h)

/-- Classical étale (H^0) of a field identifies with continuous (H^0)
of its absolute Galois group acting on the discrete geometric stalk. -/
def fieldEtaleContinuousH0Equiv :
    (etaleModuleCohomologyFunctor (S) R 0).obj F ≃+
      (fieldEtaleContinuousCohomology K R 0).obj F := by
  change _ ≃+ continuousCohomology 0 (fieldEtaleStalkTopRepObj K R F)
  let zero := ContinuousCohomology.zeroIso (fieldEtaleStalkTopRepObj K R F)
  exact (etaleH0ModuleSectionsEquiv (S) R F).trans
    ((fieldEtaleSectionsEquivStalkInvariants K R F).toAddEquiv.trans
      ((fieldEtaleStalkInvariantsEquivTopRep K R F).toAddEquiv.trans
        zero.symm.toContinuousLinearEquiv.toLinearEquiv.toAddEquiv))

private theorem fieldEtaleContinuousH0Equiv_eval (x : (etaleModuleCohomologyFunctor (S) R 0).obj F) :
    ((ContinuousCohomology.zeroIso (fieldEtaleStalkTopRepObj K R F)).hom
      (fieldEtaleContinuousH0Equiv K R F x)).val =
    (fieldEtaleSectionsEquivStalkInvariants K R F (etaleH0ModuleSectionsEquiv (S) R F x)).val := by
  let e := ContinuousCohomology.zeroIso (fieldEtaleStalkTopRepObj K R F)
  let m := fieldEtaleSectionsEquivStalkInvariants K R F (etaleH0ModuleSectionsEquiv (S) R F x)
  let m' := fieldEtaleStalkInvariantsEquivTopRep K R F m
  change (e.hom (e.inv m')).val = m.val
  have h := ConcreteCategory.congr_hom e.inv_hom_id m'
  change e.hom (e.inv m') = m' at h
  rw [h]
  unfold m' fieldEtaleStalkInvariantsEquivTopRep
  rfl

variable {F}

/-- The actual degree-zero comparison commutes with coefficient maps. -/
theorem fieldEtaleContinuousH0Equiv_naturality {F' : Sheaf J (ModuleCat.{u} R)} (a : F ⟶ F')
    (x : (etaleModuleCohomologyFunctor (S) R 0).obj F) :
    (fieldEtaleContinuousCohomology K R 0).map a (fieldEtaleContinuousH0Equiv K R F x) =
      fieldEtaleContinuousH0Equiv K R F' ((etaleModuleCohomologyFunctor (S) R 0).map a x) := by
  let V := fieldEtaleStalkTopRepObj K R F
  let W := fieldEtaleStalkTopRepObj K R F'
  let f : V ⟶ W := (fieldEtaleStalkTopRep K R).map a
  let e := fieldEtaleContinuousH0Equiv K R F
  apply (ContinuousCohomology.zeroIso W).toContinuousLinearEquiv.injective
  apply Subtype.ext
  have h := congrArg (fun m : W.ρ.invariants ↦ m.val) (ConcreteCategory.congr_hom
    (continuousCohomologyZeroIso_naturality (V := V) (W := W) f) (e x))
  let base := Scheme.pointSmallEtale (affineCollisionMap K (AlgebraicClosure K))
  change ((ContinuousCohomology.zeroIso W).hom
      ((fieldEtaleContinuousCohomology K R 0).map a (e x))).val =
    base.sheafFiber.map a (((ContinuousCohomology.zeroIso V).hom (e x)).val) at h
  change ((ContinuousCohomology.zeroIso W).hom
      ((fieldEtaleContinuousCohomology K R 0).map a (e x))).val = _
  rw [h]
  change base.sheafFiber.map a (((ContinuousCohomology.zeroIso V).hom
      (fieldEtaleContinuousH0Equiv K R F x)).val) =
    ((ContinuousCohomology.zeroIso W).hom
      (fieldEtaleContinuousH0Equiv K R F' ((etaleModuleCohomologyFunctor (S) R 0).map a x))).val
  rw [fieldEtaleContinuousH0Equiv_eval, fieldEtaleContinuousH0Equiv_eval,
    etaleH0ModuleSectionsEquiv_naturality]
  exact congrArg Subtype.val (fieldEtaleSectionsEquivStalkInvariants_naturality K R a
    (etaleH0ModuleSectionsEquiv (S) R F x))

/-- The degree-zero comparison as a natural isomorphism of functors to
abelian groups. -/
def fieldEtaleContinuousH0Iso : etaleModuleCohomologyFunctor (S) R 0 ≅
    fieldEtaleContinuousCohomology K R 0 ⋙
      (forget₂ (TopModuleCat.{u} R) (ModuleCat.{u} R) ⋙
        forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) := by
  refine NatIso.ofComponents (fun F ↦ (fieldEtaleContinuousH0Equiv K R F).toAddCommGrpIso) ?_
  intro F F' a
  apply ConcreteCategory.hom_ext
  intro x
  exact (fieldEtaleContinuousH0Equiv_naturality K R a x).symm

end

end HodgeConjecture
