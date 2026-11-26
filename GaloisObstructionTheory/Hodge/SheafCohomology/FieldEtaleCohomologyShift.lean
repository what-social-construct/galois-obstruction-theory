module

public import GaloisObstructionTheory.Hodge.SheafCohomology.EtaleCohomologyComparison
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleSkyscraper
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section

/-!
# Dimension shifting in field étale cohomology

For a short exact sequence of module sheaves, the geometric point verifies
that its underlying abelian sheaves form a short exact sequence. Mathlib's
long exact sequence gives the connecting map and its cokernel description
when the next cohomology of the middle term vanishes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

variable (K R : Type u) [Field K] [CommRing R]

local notation "X" => Spec (CommRingCat.of K)
local notation "J" => Scheme.smallEtaleTopology (X)
local notation "Kalg" => AlgebraicClosure K
local notation "H[" n "]" => etaleModuleCohomologyFunctor (X) R n

/-- The underlying abelian sheaves of a short exact sequence of small étale
module sheaves over a field again form a short exact sequence. -/
theorem fieldEtaleUnderlyingAbelian_shortExact
    (S : ShortComplex (Sheaf (J) (ModuleCat.{u} R))) (h : S.ShortExact) :
    (S.map (sheafCompose (J) (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))).ShortExact := by
  let s : ∀ _ : Unit, Spec (CommRingCat.of (Kalg)) ⟶ X := fun _ ↦ affineCollisionMap K (Kalg)
  have hs : (⋃ i, Set.range (s i)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨(), default, Subsingleton.elim _ _⟩
  let c := Scheme.isConservative_pointSmallEtale (Ω := fun _ : Unit ↦ Kalg) s hs
  let : (J).HasSheafCompose (forget AddCommGrpCat.{u}) :=
    hasSheafCompose_of_preservesLimitsOfSize (J) (F := forget AddCommGrpCat.{u})
  apply ((c.jointlyReflectIsomorphisms AddCommGrpCat.{u}).shortExact_iff _).mpr
  rintro ⟨_, ⟨i⟩⟩
  let Φ : GrothendieckTopology.Point.{u} (J) := Scheme.pointSmallEtale (s i)
  let U : ModuleCat.{u} R ⥤ AddCommGrpCat.{u} := forget₂ _ _
  let e := Φ.sheafFiberCompIso U
  exact ShortComplex.shortExact_of_iso (S.mapNatIso e).symm
    ((h.map_of_exact (Φ.sheafFiber (A := ModuleCat.{u} R))).map_of_exact U)

/-- The étale connecting map on cohomology of underlying abelian sheaves. -/
def fieldEtaleConnecting (S : ShortComplex (Sheaf (J) (ModuleCat.{u} R)))
    (h : S.ShortExact) (n : ℕ) : (H[n]).obj S.X₃ ⟶ (H[n + 1]).obj S.X₁ :=
  AddCommGrpCat.ofHom (Sheaf.H.δ (fieldEtaleUnderlyingAbelian_shortExact K R S h) n (n + 1) rfl)

theorem fieldEtaleConnecting_naturality
    {S T : ShortComplex (Sheaf (J) (ModuleCat.{u} R))} (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (n : ℕ) :
    fieldEtaleConnecting K R S hS n ≫ (H[n + 1]).map φ.τ₁ =
      (H[n]).map φ.τ₃ ≫ fieldEtaleConnecting K R T hT n := by
  apply ConcreteCategory.hom_ext
  intro x
  let A := sheafCompose (J) (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  exact (Sheaf.H.δ_naturality n (n + 1) rfl
    (fieldEtaleUnderlyingAbelian_shortExact K R S hS)
    (fieldEtaleUnderlyingAbelian_shortExact K R T hT)
    (A.mapShortComplex.map φ) x).symm

theorem fieldEtaleConnecting_comp_zero (S : ShortComplex (Sheaf (J) (ModuleCat.{u} R)))
    (h : S.ShortExact) (n : ℕ) : (H[n]).map S.g ≫ fieldEtaleConnecting K R S h n = 0 :=
  (Sheaf.H.longSequence_exact (fieldEtaleUnderlyingAbelian_shortExact K R S h) n (n + 1) rfl).zero 1

/-- If the next cohomology of the middle sheaf vanishes, the connecting map
is a cokernel of the preceding map of étale cohomology groups. -/
def fieldEtaleConnecting_cokernel (S : ShortComplex (Sheaf (J) (ModuleCat.{u} R)))
    (h : S.ShortExact) (n : ℕ) (hI : IsZero ((H[n + 1]).obj S.X₂)) :
    IsColimit (CokernelCofork.ofπ (fieldEtaleConnecting K R S h n)
      (fieldEtaleConnecting_comp_zero K R S h n)) := by
  let h' := fieldEtaleUnderlyingAbelian_shortExact K R S h
  let T := ShortComplex.mk ((H[n]).map S.g) (fieldEtaleConnecting K R S h n)
    (fieldEtaleConnecting_comp_zero K R S h n)
  change IsColimit (CokernelCofork.ofπ T.g T.zero)
  have hg : (H[n + 1]).map S.f = 0 := hI.eq_of_tgt _ _
  let : Epi T.g :=
    (Sheaf.H.longSequence_exact₁' h' n (n + 1) rfl).epi_f hg
  have hT : T.Exact := Sheaf.H.longSequence_exact₃' h' n (n + 1) rfl
  exact hT.gIsCokernel

/-- The connecting map is invertible when both adjacent cohomology groups
of the middle sheaf vanish. -/
theorem fieldEtaleConnecting_isIso (S : ShortComplex (Sheaf (J) (ModuleCat.{u} R)))
    (h : S.ShortExact) (n : ℕ) (hI : IsZero ((H[n]).obj S.X₂))
    (hI' : IsZero ((H[n + 1]).obj S.X₂)) : IsIso (fieldEtaleConnecting K R S h n) := by
  let h' := fieldEtaleUnderlyingAbelian_shortExact K R S h
  have hf : (H[n]).map S.g = 0 := hI.eq_of_src _ _
  have hg : (H[n + 1]).map S.f = 0 := hI'.eq_of_tgt _ _
  have : Mono (fieldEtaleConnecting K R S h n) :=
    (Sheaf.H.longSequence_exact₃' h' n (n + 1) rfl).mono_g hf
  have : Epi (fieldEtaleConnecting K R S h n) :=
    (Sheaf.H.longSequence_exact₁' h' n (n + 1) rfl).epi_f hg
  exact isIso_of_mono_of_epi _

end

end HodgeConjecture
