module

public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldContinuousCohomologyShift
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleCohomologyShift
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleContinuousH0
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleInjectiveAcyclicity
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleSkyscraperAcyclicity

public section

/-!
# The natural field comparison by dimension shifting

The unit into the skyscraper sheaf of the geometric stalk is monic and
its target is acyclic for both cohomology functors. Their connecting maps
present the next cohomology groups as cokernels. An isomorphism in one
degree thus induces an isomorphism in the next, naturally in the sheaf.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

private def cokernelSequenceMap {C : Type*} [Category C] [Abelian C]
    {T : C ⥤ C} (η : 𝟭 C ⟶ T) {F F' : C} (a : F ⟶ F') :
    ShortComplex.cokernelSequence (η.app F) ⟶ ShortComplex.cokernelSequence (η.app F') := by
  have w : η.app F ≫ T.map a = a ≫ η.app F' := (η.naturality a).symm
  refine ShortComplex.homMk a (T.map a)
    (cokernel.map (η.app F) (η.app F') a (T.map a) w) w.symm ?_
  change T.map a ≫ cokernel.π (η.app F') =
    cokernel.π (η.app F) ≫ cokernel.map (η.app F) (η.app F') a (T.map a) w
  simp only [cokernel.π_desc]

variable (K R : Type u) [Field K] [CommRing R]

local notation "Ω" => AlgebraicClosure K
local notation "S" => Spec (CommRingCat.of K)
local notation "J" => Scheme.smallEtaleTopology (S)
local notation "Sh" => Sheaf J (ModuleCat R)
local notation "Φ" => Scheme.pointSmallEtale (affineCollisionMap K (Ω))
local notation "Fiber" => GrothendieckTopology.Point.sheafFiber (A := ModuleCat R) (Φ)
local notation "adj" => fieldEtaleSkyscraperAdjunction K (Ω) R
local notation "E[" n "]" => etaleModuleCohomologyFunctor (S) R n

private abbrev skyscraperSequence (F : Sh) : ShortComplex Sh :=
  ShortComplex.cokernelSequence ((adj).unit.app F)

private theorem skyscraperSequence_shortExact (F : Sh) : (skyscraperSequence K R F).ShortExact := by
  refine ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _) ?_ ?_
  · exact fieldEtaleSkyscraperUnit_mono K (Ω) R F
  · infer_instance

variable [TopologicalSpace R] [DiscreteTopology R]

local notation "C[" n "]" => fieldContinuousAbelianCohomology K R n

/-- Extend a natural comparison by one degree through the two connecting
maps of the canonical acyclic short exact sequence. -/
private def fieldEtaleContinuousComparisonSucc (n : ℕ) (e : (E[n]) ≅ (C[n])) :
    (E[n + 1]) ≅ (C[n + 1]) := by
  let P (F : Sh) := skyscraperSequence K R F
  let hP (F : Sh) := skyscraperSequence_shortExact K R F
  let dE (F : Sh) := fieldEtaleConnecting K R (P F) (hP F) n
  let dC (F : Sh) := fieldContinuousAbelianConnecting K R (P F) (hP F) n
  let cE (F : Sh) := fieldEtaleConnecting_cokernel K R (P F) (hP F) n
    (fieldEtaleSkyscraper_isZero_succ K R n ((Fiber).obj F))
  let U := forget₂ (TopModuleCat.{u} R) (ModuleCat.{u} R) ⋙
    forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let cC (F : Sh) := fieldContinuousAbelianConnecting_cokernel K R (P F) (hP F) n
    (U.map_isZero (fieldEtaleContinuousCohomology_isZero_succ_of_skyscraper K R n ((Fiber).obj F)))
  let a (F : Sh) := Arrow.isoMk' ((E[n]).map (P F).g) ((C[n]).map (P F).g)
    (e.app (P F).X₂) (e.app (P F).X₃) (e.hom.naturality (P F).g).symm
  let b (F : Sh) : (E[n + 1]).obj F ≅ (C[n + 1]).obj F :=
    CokernelCofork.mapIsoOfIsColimit (cE F) (cC F) (a F)
  have hb (F : Sh) : dE F ≫ (b F).hom = e.hom.app (P F).X₃ ≫ dC F :=
    CokernelCofork.π_mapOfIsColimit (cE F) _ (a F).hom
  refine NatIso.ofComponents b ?_
  intro F F' f
  let φ : P F ⟶ P F' := cokernelSequenceMap (adj).unit f
  have he : dE F ≫ (E[n + 1]).map f = (E[n]).map φ.τ₃ ≫ dE F' :=
    fieldEtaleConnecting_naturality K R φ (hP F) (hP F') n
  have hc : dC F ≫ (C[n + 1]).map f = (C[n]).map φ.τ₃ ≫ dC F' :=
    fieldContinuousAbelianConnecting_naturality K R φ (hP F) (hP F') n
  let : Epi (dE F) := Cofork.IsColimit.epi (cE F)
  apply (cancel_epi (dE F)).mp
  calc
    dE F ≫ (E[n + 1]).map f ≫ (b F').hom = (E[n]).map φ.τ₃ ≫ dE F' ≫ (b F').hom := by
      rw [← Category.assoc, he, Category.assoc]
    _ = (E[n]).map φ.τ₃ ≫ e.hom.app (P F').X₃ ≫ dC F' := by rw [hb F']
    _ = e.hom.app (P F).X₃ ≫ (C[n]).map φ.τ₃ ≫ dC F' := by
      rw [← Category.assoc, e.hom.naturality, Category.assoc]
    _ = dE F ≫ (b F).hom ≫ (C[n + 1]).map f := by
      rw [← hc, ← Category.assoc, ← hb F, Category.assoc]

/-- Étale cohomology of a field identifies naturally with continuous
cohomology of its discrete geometric stalk as an abelian group. -/
def fieldEtaleContinuousComparisonIso : (n : ℕ) → (E[n]) ≅ (C[n])
  | 0 => fieldEtaleContinuousH0Iso K R
  | n + 1 => fieldEtaleContinuousComparisonSucc K R n (fieldEtaleContinuousComparisonIso n)

@[simp]
theorem fieldEtaleContinuousComparisonIso_zero :
    fieldEtaleContinuousComparisonIso K R 0 = fieldEtaleContinuousH0Iso K R := by
  rw [fieldEtaleContinuousComparisonIso]

end

end HodgeConjecture
