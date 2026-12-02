import NRRG.Cutoff.PolynomialSuperlinear.AP.Normalized.EnvelopeIdentity

/-!
# Normalized AP second-moment bound with explicit exponent gaps

This theorem combines the finite polynomial-ceiling estimate with the
exact algebraic normalization identity. The asymptotic squeeze is separate.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The normalized second moment is bounded by the explicit two-gap
logarithmic envelope for every integer capacity at least four. -/
theorem benchmarkAPSecondMoment_normalized_le_actual_gaps
    (C : ℕ) (p : ℝ) (hC : 4 ≤ C) (hp : 1 < p) :
    (C : ℝ) ^ (p - 1 / p) *
        benchmarkAPSecondMoment C (Nat.ceil ((C : ℝ) ^ p)) ≤
      ((1 + Real.log 2 + p) / 2) *
          ((1 + Real.log (C : ℝ)) / (C : ℝ) ^ (1 + 1 / p)) +
        (30 * (1 + Real.log 2 + p) ^ 2) *
          ((1 + Real.log (C : ℝ)) ^ 2 /
            (C : ℝ) ^ ((p - 1) ^ 2 / p)) := by
  have hCpos : (0 : ℝ) < (C : ℝ) := by
    exact_mod_cast (show 0 < C by omega)
  have hpne : p ≠ 0 := ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1) hp)
  calc
    (C : ℝ) ^ (p - 1 / p) *
        benchmarkAPSecondMoment C (Nat.ceil ((C : ℝ) ^ p)) ≤
      (C : ℝ) ^ (p - 1 / p) *
        (((1 + Real.log 2 + p) * (1 + Real.log (C : ℝ))) /
            (2 * (C : ℝ) * (C : ℝ) ^ p) +
          30 * (C : ℝ) ^ 2 *
            (((1 + Real.log 2 + p) ^ 2 *
                (1 + Real.log (C : ℝ)) ^ 2) /
              ((C : ℝ) ^ p) ^ 2)) :=
      benchmarkAPSecondMoment_normalized_le_factored_envelope C p hC hp
    _ = _ := ap_normalized_finite_envelope_eq_actual_gaps (C : ℝ) p hCpos hpne

end
end NRRGProportionalCutoff
