module

public import GaloisObstructionTheory.Hodge.Boundary.Different
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The two branches of the square cover

For the affine chart of the map `t = x²`, the other coordinate satisfies
`y² = x²`. Evaluation at `x` is the diagonal and evaluation at `-x` is the
second branch. Their selector exists over a coefficient ring precisely when
`2x` is invertible. At the origin the fiber of the cover has dimension two.
-/

set_option autoImplicit false

namespace HodgeConjecture.SquareCover

open Polynomial
open scoped Polynomial

noncomputable section

variable {R : Type*} [CommRing R]

/-- The second-coordinate equation after base change along the first sheet. -/
def equation (x : R) : R[X] := (X - C x) * (X + C x)

theorem equation_eq (x : R) : equation x = X ^ 2 - C (x ^ 2) := by
  rw [equation, map_pow]
  ring

abbrev Collision (x : R) := AdjoinRoot (equation x)

/-- Restriction to the diagonal branch. -/
def diagonal (x : R) : Collision x →+* R :=
  AdjoinRoot.lift (RingHom.id R) x (by simp [equation])

/-- Restriction to the branch with second coordinate `-x`. -/
def residual (x : R) : Collision x →+* R :=
  AdjoinRoot.lift (RingHom.id R) (-x) (by simp [equation])

/-- Over the locus where `2x` is a unit the selector is `(y+x)/(2x)`. -/
def diagonalProjector (x : R) (h : IsUnit (2 * x)) : Collision x :=
  AdjoinRoot.of (equation x) (↑h.unit⁻¹ : R) *
    (AdjoinRoot.root (equation x) + AdjoinRoot.of (equation x) x)

theorem diagonalProjector_evaluations (x : R) (h : IsUnit (2 * x)) :
    diagonal x (diagonalProjector x h) = 1 ∧ residual x (diagonalProjector x h) = 0 := by
  simp [diagonalProjector, diagonal, residual, ← two_mul]

theorem diagonalProjector_isIdempotent (x : R) (h : IsUnit (2 * x)) :
    IsIdempotentElem (diagonalProjector x h) := by
  let y := AdjoinRoot.root (equation x)
  let b := AdjoinRoot.of (equation x) x
  let c := AdjoinRoot.of (equation x) (↑h.unit⁻¹ : R)
  have hrel : (y - b) * (y + b) = 0 := by
    simpa only [equation, eval₂_mul, eval₂_sub, eval₂_add, eval₂_X, eval₂_C, y, b]
      using AdjoinRoot.eval₂_root (equation x)
  have hu : c * (2 * b) = 1 := by
    simpa only [map_mul, map_ofNat, map_one, c, b] using
      congrArg (AdjoinRoot.of (equation x)) h.val_inv_mul
  change c * (y + b) * (c * (y + b)) = c * (y + b)
  linear_combination c ^ 2 * hrel + c * (y + b) * hu

/-- Even without requiring idempotence, separating the two branch values forces
the denominator `2x` to be a unit. -/
theorem exists_branch_selector_iff (x : R) :
    (∃ e : Collision x, diagonal x e = 1 ∧ residual x e = 0) ↔ IsUnit (2 * x) := by
  constructor
  · rintro ⟨e, he, hr⟩
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective e
    have hd : p.eval x = 1 := by simpa [diagonal] using he
    have hs : p.eval (-x) = 0 := by simpa [residual] using hr
    apply isUnit_iff_dvd_one.mpr
    simpa [hd, hs, ← two_mul] using sub_dvd_eval_sub x (-x) p
  · exact fun h ↦ ⟨diagonalProjector x h, diagonalProjector_evaluations x h⟩

/-- Any coefficient ring mapping the first coordinate to zero in a nonzero
residue ring excludes a lift of the generic diagonal selector. -/
theorem no_selector_over_origin {k : Type*} [CommRing k] [Nontrivial k]
    (x : R) (specialize : R →+* k) (hx : specialize x = 0) :
    ¬ ∃ e : Collision x, diagonal x e = 1 ∧ residual x e = 0 := by
  intro he
  have hu := ((exists_branch_selector_iff x).mp he).map specialize
  simp [hx] at hu

private theorem ker_diagonal (x : R) :
    RingHom.ker (diagonal x) = Ideal.span {AdjoinRoot.mk (equation x) (X - C x)} := by
  let q := AdjoinRoot.mk (equation x)
  have h : (diagonal x).comp q = evalRingHom x := by
    apply RingHom.ext
    intro p
    simp [diagonal, q]
  calc
    RingHom.ker (diagonal x) = ((RingHom.ker (diagonal x)).comap q).map q :=
      (Ideal.map_comap_of_surjective q AdjoinRoot.mk_surjective _).symm
    _ = _ := by rw [RingHom.comap_ker, h, ker_evalRingHom, Ideal.map_span, Set.image_singleton]

/-- The residual branch ideal annihilates the diagonal ideal. -/
theorem annihilator_ker_diagonal (x : R) :
    (RingHom.ker (diagonal x)).annihilator =
      Ideal.span {AdjoinRoot.mk (equation x) (X + C x)} := by
  let f : R[X] := X - C x
  let g : R[X] := X + C x
  let q := AdjoinRoot.mk (equation x)
  rw [ker_diagonal]
  change (Ideal.span {q f}).annihilator = Ideal.span {q g}
  apply le_antisymm
  · intro z hz
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    have hp : q p * q f = 0 :=
      Submodule.mem_annihilator.mp hz _ (Ideal.mem_span_singleton_self _)
    rw [← map_mul] at hp
    obtain ⟨r, hr⟩ := (AdjoinRoot.mk_eq_zero (f := equation x)).mp hp
    have heq : p * f = f * g * r := hr
    have hcancel : p = g * r := by
      apply (monic_X_sub_C x).isRegular.1
      change f * p = f * (g * r)
      linear_combination heq
    exact Ideal.mem_span_singleton.mpr ⟨q r, by rw [hcancel, map_mul]⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    apply Submodule.mem_annihilator.mpr
    intro z hz
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hz
    have hrel : q g * q f = 0 := by
      rw [mul_comm, ← map_mul]
      exact AdjoinRoot.mk_self
    change q g * (q f * r) = 0
    rw [← mul_assoc, hrel, zero_mul]

/-- Branch contact on the diagonal is cut out by the derivative `2x`. -/
theorem noetherDifferentIdeal_diagonal (x : R) :
    noetherDifferentIdeal (diagonal x) = Ideal.span {2 * x} := by
  rw [noetherDifferentIdeal, annihilator_ker_diagonal, Ideal.map_span, Set.image_singleton]
  simp [diagonal, two_mul]

/-- The contact quotient compares directly to the model's different quotient. -/
def contactEquiv (x : R) :
    ContactRing (RingHom.ker (diagonal x)) ≃+* R ⧸ Ideal.span {2 * x} :=
  (contactRingEquivNoetherDifferentQuotient (diagonal x)
    (fun a ↦ ⟨AdjoinRoot.of (equation x) a, by simp [diagonal]⟩)).trans
    (Ideal.quotEquivOfEq (noetherDifferentIdeal_diagonal x))

/-- At the branch point the fiber algebra is the doubled point. -/
theorem origin_fiber_finrank (k : Type*) [Field k] :
    Module.finrank k (Collision (0 : k)) = 2 := by
  change Module.finrank k (k[X] ⧸ Ideal.span {equation (0 : k)}) = 2
  rw [finrank_quotient_span_eq_natDegree, equation_eq]
  simp

end

end HodgeConjecture.SquareCover
