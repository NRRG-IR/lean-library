import NRRG.Cutoff.PolynomialSuperlinear.AP.Logarithmic.LogSquaredDecayLimit

/-!
# Transferring logarithmic envelopes between cutoffs

A monotonicity lemma used to replace the logarithm at an integer cutoff
by the logarithm at a convenient real upper bound. This is a finite,
pointwise step toward the polynomial-cutoff asymptotic theorem.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The positive squared logarithmic envelope is monotone on `[1, ∞)`. -/
theorem ap_one_add_log_sq_mono {x y : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ y) :
    (1 + Real.log x) ^ 2 ≤ (1 + Real.log y) ^ 2 := by
  have hy : 1 ≤ y := le_trans hx hxy
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlog : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  nlinarith

/-- If a cutoff lies above `x` and below `y`, its squared logarithmic
factor can be bounded using only the upper endpoint `y`. -/
theorem ap_log_cutoff_sandwich {x k y : ℝ}
    (hx : 1 ≤ x) (hxk : x ≤ k) (hky : k ≤ y) :
    (1 + Real.log k) ^ 2 ≤ (1 + Real.log y) ^ 2 := by
  exact ap_one_add_log_sq_mono (le_trans hx hxk) hky

end
end NRRGProportionalCutoff
