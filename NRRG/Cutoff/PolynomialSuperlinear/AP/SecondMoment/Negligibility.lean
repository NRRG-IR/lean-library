import NRRG.Cutoff.PolynomialSuperlinear.AP.Normalized.ActualGapBound
import NRRG.Cutoff.PolynomialSuperlinear.AP.Normalized.EnvelopeLimit

/-!
# Negligibility of the polynomial-cutoff benchmark AP second moment

For p > 1, the benchmark AP second moment at K = ceil(C^p), multiplied
by C^(p - 1/p), converges to zero along natural capacities C.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The benchmark AP second moment is nonnegative. -/
theorem benchmarkAPSecondMoment_nonneg (C K : ℕ) :
    0 ≤ benchmarkAPSecondMoment C K := by
  unfold benchmarkAPSecondMoment maskMean
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro m hm
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro R hR
      exact sq_nonneg _
    · exact_mod_cast (Nat.zero_le (K.choose m.val))
  · positivity

/-- At any superlinear polynomial cutoff, the benchmark AP second moment
is little-o of the comparison scale C^(-(p - 1/p)). -/
theorem benchmarkAPSecondMoment_polynomial_normalized_tendsto_zero
    (p : ℝ) (hp : 1 < p) :
    Filter.Tendsto
      (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
        benchmarkAPSecondMoment C (Nat.ceil ((C : ℝ) ^ p)))
      Filter.atTop (nhds 0) := by
  have hgap1 : (p + 1) - (p - 1 / p) = 1 + 1 / p := by ring
  have hgap2 : (2 * p - 2) - (p - 1 / p) = (p - 1) ^ 2 / p := by
    have hp0 : p ≠ 0 := ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1) hp)
    field_simp
    ring
  have hupper : Filter.Tendsto
      (fun C : ℕ =>
        ((1 + Real.log 2 + p) / 2) *
          ((1 + Real.log (C : ℝ)) / (C : ℝ) ^ (1 + 1 / p)) +
        (30 * (1 + Real.log 2 + p) ^ 2) *
          ((1 + Real.log (C : ℝ)) ^ 2 /
            (C : ℝ) ^ ((p - 1) ^ 2 / p)))
      Filter.atTop (nhds 0) := by
    have h := (ap_normalized_log_envelope_tendsto p hp).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    rw [hgap1, hgap2] at h
    exact h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper
  · filter_upwards with C
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (benchmarkAPSecondMoment_nonneg C _)
  · filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
    exact benchmarkAPSecondMoment_normalized_le_actual_gaps C p hC hp

end
end NRRGProportionalCutoff
