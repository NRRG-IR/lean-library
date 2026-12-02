import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.QuadraticCutoffCertificate

/-!
# Exponent-gap certificates for superlinear AP second-moment decay

The four-support compact envelope has two asymptotic scales,
`C ^ (-(p+1)) * log C` and `C ^ (-(2*p-2)) * (log C)^2`.
Both decay faster than `C ^ (-(p-1/p))` for every `p > 1`.
This file proves the exact algebraic gaps, without claiming the
analytic little-o theorem (which requires separate log-power limits).
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The singleton contribution has a strictly positive exponent gap. -/
theorem apSingleton_exponent_gap (p : ℝ) (hp : 1 < p) :
    0 < (p + 1) - (p - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have hinv : 0 < 1 / p := one_div_pos.mpr hp0
  linarith

/-- Exact factorization of the four-rank exponent gap. -/
theorem apFourRank_exponent_gap_exact (p : ℝ) (hp : 1 < p) :
    (2 * p - 2) - (p - 1 / p) = (p - 1) ^ 2 / p := by
  have hp0 : p ≠ 0 := ne_of_gt (by linarith : 0 < p)
  field_simp
  ring

/-- The four-rank gap is positive for every superlinear exponent. -/
theorem apFourRank_exponent_gap (p : ℝ) (hp : 1 < p) :
    0 < (2 * p - 2) - (p - 1 / p) := by
  rw [apFourRank_exponent_gap_exact p hp]
  have hp0 : 0 < p := by linarith
  have hsq : 0 < (p - 1) ^ 2 := sq_pos_of_pos (by linarith)
  exact div_pos hsq hp0

end
end NRRGProportionalCutoff
