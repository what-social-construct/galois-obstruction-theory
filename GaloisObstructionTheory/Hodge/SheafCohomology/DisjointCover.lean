module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf

@[expose] public section

/-!
# Sheaf sections over a two-piece disjoint cover

The two restrictions of a sheaf give a product whenever the covering
arrows are monomorphisms and their pullback has an empty cover. The proof
uses the unique amalgamation of pairs of sections.
-/

set_option autoImplicit false

namespace HodgeConjecture

open CategoryTheory CategoryTheory.Limits Opposite

/-- Over a cover by two monomorphisms, an empty cover of their intersection
makes the two restrictions a limiting binary fan. -/
noncomputable def isLimitSheafBinaryFanOfDisjointCover {C D : Type*} [Category C] [Category D]
    {A B W I : C} (J : GrothendieckTopology C) (F : Sheaf J D) (a : A ⟶ W) (b : B ⟶ W)
    [Mono a] [Mono b] (hcover : Sieve.ofArrows (pair A B).obj (BinaryCofan.mk a b).ι.app ∈ J W)
    {x : I ⟶ A} {y : I ⟶ B} (hdisjoint : IsPullback x y a b)
    (hempty : (⊥ : Sieve I) ∈ J I) :
    IsLimit (BinaryFan.mk (F.obj.map a.op) (F.obj.map b.op)) := by
  have lifts (s : BinaryFan (F.obj.obj (op A)) (F.obj.obj (op B))) :
      ∃! m : s.pt ⟶ F.obj.obj (op W), m ≫ F.obj.map a.op = s.fst ∧ m ≫ F.obj.map b.op = s.snd := by
    let P := F.obj ⋙ coyoneda.obj (op s.pt)
    have sheafP : Presieve.IsSheaf J P := F.property s.pt
    have emptyEqual {m n : s.pt ⟶ F.obj.obj (op I)} : m = n := by
      apply (sheafP ⊥ hempty).isSeparatedFor.ext
      intro _ _ hf
      exact False.elim hf
    let c := BinaryCofan.mk a b
    let pieces : ∀ i : Discrete WalkingPair, P.obj (op ((pair A B).obj i))
      | ⟨.left⟩ => s.fst
      | ⟨.right⟩ => s.snd
    have cross {V : C} (u : V ⟶ A) (v : V ⟶ B) (h : u ≫ a = v ≫ b) :
        s.fst ≫ F.obj.map u.op = s.snd ≫ F.obj.map v.op := by
      have hI : s.fst ≫ F.obj.map x.op = s.snd ≫ F.obj.map y.op := emptyEqual
      have hV := congrArg (fun m : s.pt ⟶ F.obj.obj (op I) =>
        m ≫ F.obj.map (hdisjoint.lift u v h).op) hI
      simpa only [Category.assoc, ← Functor.map_comp, ← op_comp, IsPullback.lift_fst,
        IsPullback.lift_snd] using hV
    have compatible : Presieve.Arrows.Compatible P c.ι.app pieces := by
      intro i j V u v h
      rcases i with ⟨_|_⟩ <;> rcases j with ⟨_|_⟩
      · exact congrArg (fun k : V ⟶ A => s.fst ≫ F.obj.map k.op) ((cancel_mono a).mp h)
      · exact cross u v h
      · exact (cross v u h.symm).symm
      · exact congrArg (fun k : V ⟶ B => s.snd ≫ F.obj.map k.op) ((cancel_mono b).mp h)
    have amalgamate : (Presieve.ofArrows (pair A B).obj c.ι.app).IsSheafFor P :=
      (Presieve.isSheafFor_iff_generate _).mpr (sheafP _ hcover)
    rw [Presieve.isSheafFor_arrows_iff] at amalgamate
    obtain ⟨m, hm, unique⟩ := amalgamate pieces compatible
    refine ⟨m, ⟨hm ⟨.left⟩, hm ⟨.right⟩⟩, ?_⟩
    rintro n ⟨h₁, h₂⟩
    apply unique n
    rintro ⟨_|_⟩
    · exact h₁
    · exact h₂
  exact BinaryFan.isLimitMk (fun s => (lifts s).exists.choose)
    (fun s => (lifts s).exists.choose_spec.1) (fun s => (lifts s).exists.choose_spec.2)
    (fun s _ h₁ h₂ => (lifts s).unique ⟨h₁, h₂⟩ (lifts s).exists.choose_spec)

end HodgeConjecture
