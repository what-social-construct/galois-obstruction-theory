module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Two-sample recovery for the modes 1/2 and 1/3

The first two samples determine the two amplitudes. At integer amplitudes,
rounding the inverse sampling map still recovers both coordinates when each
sample has error strictly smaller than 1/18.
-/

namespace GaloisObstructionTheory.CaseStudies.ModeRecovery

/-- Values at times zero and one of the sequence with amplitudes a and b. -/
def samples (a b : ℚ) : ℚ × ℚ :=
  (a + b, a / 2 + b / 3)

/-- The rational inverse of the two-by-two sampling matrix. -/
def amplitudes (y : ℚ × ℚ) : ℚ × ℚ :=
  (-2 * y.1 + 6 * y.2, 3 * y.1 - 6 * y.2)

theorem amplitudes_samples (a b : ℚ) : amplitudes (samples a b) = (a, b) := by
  apply Prod.ext <;> dsimp [amplitudes, samples] <;> ring

/-- Recover integer amplitudes by rounding each inverse coordinate. -/
def decode (y : ℚ × ℚ) : ℤ × ℤ :=
  (round (amplitudes y).1, round (amplitudes y).2)

/-- The decoder is a left inverse to sampling in the presence of a
coordinatewise error strictly smaller than 1/18. -/
theorem decode_samples_add_error (a b : ℤ) (η : ℚ × ℚ)
    (h₀ : |η.1| < 1 / 18) (h₁ : |η.2| < 1 / 18) :
    decode (samples a b + η) = (a, b) := by
  obtain ⟨lo₀, hi₀⟩ := abs_lt.mp h₀
  obtain ⟨lo₁, hi₁⟩ := abs_lt.mp h₁
  apply Prod.ext <;> apply round_eq_iff.mpr <;> constructor <;>
    dsimp [amplitudes, samples] <;> linarith

/-- The perturbed samples (1, 17/24) decode to (2, -1). -/
theorem decode_worked_example : decode (1, 17 / 24) = (2, -1) := by
  apply Prod.ext <;> apply round_eq_iff.mpr <;> constructor <;> norm_num [amplitudes]

end GaloisObstructionTheory.CaseStudies.ModeRecovery
