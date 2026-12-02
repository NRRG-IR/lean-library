import NRRG.Cutoff.PolynomialSuperlinear.Moments

/-!
# Polynomial superlinear cutoff: exact finite-risk decomposition

This module isolates the AP-dependent terms of the finite benchmark MSE.
The identity is exact for every C, K, m and exponent s; no asymptotic
hypothesis is used.  It is a stepping stone, not the AP negligibility theorem.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators

/-- The conditional squared error is the NRRG second moment, minus twice
its cross moment with AP, plus the AP second moment. -/
theorem conditional_squared_error_decomposition (C K m : ℕ) (s : ℝ) :
    maskMean K m (fun R => (nrrg C s R - ap C R) ^ 2) =
      maskMean K m (fun R => (nrrg C s R) ^ 2) -
        2 * maskMean K m (fun R => nrrg C s R * ap C R) +
        maskMean K m (fun R => (ap C R) ^ 2) := by
  unfold maskMean
  have hpoint (R : Finset (Fin K)) :
      (nrrg C s R - ap C R) ^ 2 =
        (nrrg C s R) ^ 2 - 2 * (nrrg C s R * ap C R) +
          (ap C R) ^ 2 := by ring
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum]
  ring

/-- A scalar inequality for the two components of an approximation error.
This can later be combined with the exact conditional moment formulas. -/
theorem squared_error_two_sided (x y : ℝ) :
    x ^ 2 - 2 * |x| * |y| ≤ (x - y) ^ 2 ∧
      (x - y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  constructor
  · have hxy : x * y ≤ |x| * |y| := by
      calc
        x * y ≤ |x * y| := le_abs_self _
        _ = |x| * |y| := abs_mul x y
    nlinarith [sq_nonneg y]
  · nlinarith [sq_nonneg (x + y)]

end NRRGProportionalCutoff
