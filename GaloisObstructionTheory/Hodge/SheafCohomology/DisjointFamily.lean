module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf

public section

/-!
# Sheaf sections over a disjoint covering family

When a covering family consists of monomorphisms and every overlap of
distinct members has an empty covering sieve, restriction to the members
exhibits sections as a product. The proof uses unique amalgamation.
-/

set_option autoImplicit false

namespace HodgeConjecture

open CategoryTheory CategoryTheory.Limits Opposite

/-- Restrictions along a disjoint covering family form a limiting fan.
The index type is arbitrary. -/
noncomputable def isLimitSheafFanOfDisjointFamily {C D ι : Type*} [Category C] [Category D]
    {W : C} {U : ι → C} (J : GrothendieckTopology C) (F : Sheaf J D)
    (a : ∀ i, U i ⟶ W) [∀ i, Mono (a i)] [∀ i j, HasPullback (a i) (a j)]
    (hcover : Sieve.ofArrows U a ∈ J W)
    (hempty : ∀ {i j}, i ≠ j →
      (⊥ : Sieve (pullback (a i) (a j))) ∈ J (pullback (a i) (a j))) :
    IsLimit (Fan.mk (F.obj.obj (op W)) (fun i ↦ F.obj.map (a i).op)) := by
  classical
  have lifts (s : Fan (fun i ↦ F.obj.obj (op (U i)))) :
      ∃! m : s.pt ⟶ F.obj.obj (op W), ∀ i, m ≫ F.obj.map (a i).op = s.proj i := by
    let P := F.obj ⋙ coyoneda.obj (op s.pt)
    have sheafP : Presieve.IsSheaf J P := F.property s.pt
    have compatible : Presieve.Arrows.Compatible P a (fun i ↦ s.proj i) := by
      intro i j V u v h
      by_cases hij : i = j
      · subst j
        exact congrArg (fun k : V ⟶ U i ↦ s.proj i ≫ F.obj.map k.op)
          ((cancel_mono (a i)).mp h)
      · let T := pullback (a i) (a j)
        have hT : s.proj i ≫ F.obj.map (pullback.fst (a i) (a j)).op =
            s.proj j ≫ F.obj.map (pullback.snd (a i) (a j)).op := by
          apply (sheafP ⊥ (hempty hij)).isSeparatedFor.ext
          intro _ _ hf
          exact False.elim hf
        have hV := congrArg (fun m : s.pt ⟶ F.obj.obj (op T) =>
          m ≫ F.obj.map (pullback.lift u v h).op) hT
        change s.proj i ≫ F.obj.map u.op = s.proj j ≫ F.obj.map v.op
        simpa only [Category.assoc, ← Functor.map_comp, ← op_comp, pullback.lift_fst,
          pullback.lift_snd] using hV
    have amalgamate : (Presieve.ofArrows U a).IsSheafFor P :=
      (Presieve.isSheafFor_iff_generate _).mpr (sheafP _ hcover)
    rw [Presieve.isSheafFor_arrows_iff] at amalgamate
    exact amalgamate (fun i ↦ s.proj i) compatible
  exact
    { lift := fun s ↦ (lifts s).exists.choose
      fac := fun s i ↦ (lifts s).exists.choose_spec i.as
      uniq := fun s m h ↦ (lifts s).unique (fun i ↦ h ⟨i⟩) (lifts s).exists.choose_spec }

end HodgeConjecture
