module

public import GaloisObstructionTheory.Hodge.SheafCohomology.ContinuousCochainEvaluation
public import GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleStalkRepresentation
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import all GaloisObstructionTheory.Hodge.SheafCohomology.FieldEtaleStalkRepresentation

public section

/-!
# Exactness of continuous cochains with discrete coefficients

After evaluation at the identity in the outermost coinduced factor,
the degreewise coefficient maps act by iterated postcomposition.
An embedded kernel and a continuous section of the quotient survive
postcomposition on spaces of continuous functions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open CategoryTheory ContinuousCohomology TopRep Topology

universe u

noncomputable section

variable {R G : Type u} [CommRing R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {V W U : TopRep.{u} R G}

omit [Group G] [IsTopologicalGroup G] in
/-- In the kernel of a postcomposition map, the lift is continuous because
the first coefficient map induces the topology on its domain. -/
private theorem continuousMap_postcomp_exact
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [Zero Z] (f : C(X, Y)) (g : C(Y, Z)) (hf : IsEmbedding f) (hfg : Function.Exact f g) :
    Function.Exact (f.comp : C(G, X) → C(G, Y)) (g.comp : C(G, Y) → C(G, Z)) := by
  intro b
  constructor
  · intro hb
    have hb' (t : G) : g (b t) = 0 := DFunLike.congr_fun hb t
    choose lift hlift using fun t ↦ (hfg (b t)).mp (hb' t)
    let a : C(G, X) := ⟨lift, hf.continuous_iff.mpr (by
      rw [show f ∘ lift = b from funext hlift]
      exact b.continuous)⟩
    exact ⟨a, ContinuousMap.ext hlift⟩
  · rintro ⟨a, rfl⟩
    exact ContinuousMap.ext (fun t ↦ hfg.apply_apply_eq_zero (a t))

local notation "resMap" => resolutionMap (ContinuousMonoidHom.id G)

private theorem resolutionMap_id_succ (f : V ⟶ W) (n : ℕ) :
    resMap f (n + 1) = (coind₁Functor R G).map (resMap f n) := by
  rw [resolutionMap_succ]
  ext b t
  rfl

private theorem resolutionMap_add (f g : V ⟶ W) (n : ℕ) :
    resMap (f + g) n = resMap f n + resMap g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [resolutionMap_id_succ, ih]
    exact (coind₁Functor R G).map_add

instance continuousCoefficientCochains_additive : (continuousCoefficientCochains R (G₀ := G)).Additive where
  map_add {V W f g} := by
    ext n : 1
    change invariantsResMap (MonoidHom.id G) (resMap (f + g) (n + 1)) =
      invariantsResMap (MonoidHom.id G) (resMap f (n + 1)) +
        invariantsResMap (MonoidHom.id G) (resMap g (n + 1))
    rw [resolutionMap_add]
    apply ConcreteCategory.hom_ext
    intro b
    apply Subtype.ext
    rfl

/-- Iterated postcomposition retains the kernel embedding, exactness,
and a continuous section of the quotient map. -/
private theorem continuousResolution_shortExact [DiscreteTopology W] [DiscreteTopology U]
    (f : V ⟶ W) (g : W ⟶ U) (hf : Function.Injective f.hom)
    (hfg : Function.Exact f.hom g.hom) (hg : Function.Surjective g.hom) (n : ℕ) :
    IsEmbedding (resMap f n).hom ∧ Function.Exact (resMap f n).hom (resMap g n).hom ∧
      ∃ s : C(resolutionX U n, resolutionX W n), Function.RightInverse s (resMap g n).hom := by
  induction n with
  | zero =>
    obtain ⟨r, hr⟩ := hf.hasLeftInverse
    obtain ⟨s, hs⟩ := hg.hasRightInverse
    exact ⟨hr.isEmbedding continuous_of_discreteTopology f.hom.continuous, hfg,
      ⟨⟨s, continuous_of_discreteTopology⟩, hs⟩⟩
  | succ n ih =>
    obtain ⟨hn, hpair, s, hs⟩ := ih
    let fn : C(resolutionX V n, resolutionX W n) := (resMap f n).hom.toContinuousLinearMap
    let gn : C(resolutionX W n, resolutionX U n) := (resMap g n).hom.toContinuousLinearMap
    change IsEmbedding (fn.comp : C(G, resolutionX V n) → C(G, resolutionX W n)) ∧
      Function.Exact (fn.comp : C(G, resolutionX V n) → C(G, resolutionX W n))
        (gn.comp : C(G, resolutionX W n) → C(G, resolutionX U n)) ∧
      ∃ s : C(C(G, resolutionX U n), C(G, resolutionX W n)), Function.RightInverse s gn.comp
    exact ⟨fn.isEmbedding_postcomp hn, continuousMap_postcomp_exact fn gn hn hpair,
      ⟨⟨s.comp, s.continuous_postcomp⟩, fun b ↦ ContinuousMap.ext (fun t ↦ hs (b t))⟩⟩

variable [LocallyCompactSpace G]

/-- A short exact sequence of discrete continuous coefficient representations
gives an injective map, exact pair, and surjective map on the actual homogeneous
continuous cochains in each degree. -/
theorem continuousCochain_maps_shortExact [DiscreteTopology W] [DiscreteTopology U]
    (hV : Continuous (fun a : G × V ↦ V.ρ a.1 a.2))
    (hW : Continuous (fun a : G × W ↦ W.ρ a.1 a.2))
    (hU : Continuous (fun a : G × U ↦ U.ρ a.1 a.2))
    (f : V ⟶ W) (g : W ⟶ U) (hf : Function.Injective f.hom)
    (hfg : Function.Exact f.hom g.hom) (hg : Function.Surjective g.hom) (n : ℕ) :
    let fn := ((continuousCoefficientCochains R).map f).f n
    let gn := ((continuousCoefficientCochains R).map g).f n
    Function.Injective fn ∧ Function.Exact fn gn ∧ Function.Surjective gn := by
  dsimp only
  let eV := continuousCochainEvaluation V hV n
  let eW := continuousCochainEvaluation W hW n
  let eU := continuousCochainEvaluation U hU n
  let fn := ((continuousCoefficientCochains R).map f).f n
  let gn := ((continuousCoefficientCochains R).map g).f n
  have hfn (x : (homogeneousCochains V).X n) : eW (fn x) = resMap f n (eV x) :=
    continuousCochainEvaluation_naturality hV hW f n x
  have hgn (y : (homogeneousCochains W).X n) : eU (gn y) = resMap g n (eW y) :=
    continuousCochainEvaluation_naturality hW hU g n y
  obtain ⟨hf', hfg', s, hs⟩ := continuousResolution_shortExact f g hf hfg hg n
  refine ⟨?_, ?_, ?_⟩
  · intro x x' h
    exact eV.injective (hf'.injective ((hfn x).symm.trans ((congrArg eW h).trans (hfn x'))))
  · intro y
    constructor
    · intro hy
      have h : resMap g n (eW y) = 0 := (hgn y).symm.trans ((congrArg eU hy).trans eU.map_zero)
      obtain ⟨x, hx⟩ := (hfg' (eW y)).mp h
      refine ⟨eV.symm x, eW.injective ?_⟩
      rw [hfn, eV.apply_symm_apply]
      exact hx
    · rintro ⟨x, rfl⟩
      apply eU.injective
      rw [hgn, hfn, eU.map_zero]
      exact hfg'.apply_apply_eq_zero (eV x)
  · intro z
    refine ⟨eW.symm (s (eU z)), eU.injective ?_⟩
    rw [hgn, eW.apply_symm_apply]
    exact hs (eU z)

end

end HodgeConjecture
