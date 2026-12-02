import NRRG.Cutoff.Proportional.Convergence

/-!
# Polynomial superlinear cutoffs: initial formal bridge

This module deliberately does NOT claim the polynomial-growth classification.
It supplies elementary, assumption-free algebraic bounds to be reused in the
second-moment and AP-negligibility arguments. The analytical asymptotics,
localization, and argmin results remain proof obligations.
-/

namespace NRRGProportionalCutoff

/-- The finite benchmark MSE is nonnegative, including degenerate cutoffs. -/
theorem finiteMSE_nonneg (C K : ℕ) (s : ℝ) :
    0 ≤ finiteMSE C K s := by
  unfold finiteMSE
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro m hm
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro hits hhits
      positivity
    · exact_mod_cast Nat.zero_le (Nat.choose K m.val)
  · positivity

/-- An elementary pointwise comparison for a squared approximation error. -/
theorem sq_error_le_twice_sq (x y : ℝ) :
    (x - y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x + y)]

/-- A lower bound from the reverse triangle inequality in squared form. -/
theorem sq_error_ge_sq_gap (x y : ℝ) :
    x ^ 2 - 2 * |x| * |y| ≤ (x - y) ^ 2 := by
  have habs : x * y ≤ |x| * |y| := by
    calc
      x * y ≤ |x * y| := le_abs_self _
      _ = |x| * |y| := abs_mul x y
  nlinarith [sq_nonneg y]

/-- A uniform perturbation estimate for squared errors. -/
theorem sq_error_perturbation (x y : ℝ) :
    |(x - y) ^ 2 - x ^ 2| ≤ 2 * |x| * |y| + y ^ 2 := by
  have hxy : |x * y| = |x| * |y| := abs_mul x y
  have hbound : |(-2 * x * y + y ^ 2)| ≤ |(-2 * x * y)| + |y ^ 2| :=
    abs_add_le _ _
  rw [show (x - y) ^ 2 - x ^ 2 = -2 * x * y + y ^ 2 by ring]
  calc
    |(-2 * x * y + y ^ 2)| ≤ |(-2 * x * y)| + |y ^ 2| := hbound
    _ = 2 * |x| * |y| + y ^ 2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        abs_of_nonneg (sq_nonneg y)]

end NRRGProportionalCutoff
