import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.Negligibility

/-!
# Stability of the negligible AP second moment under fixed coefficients

The normalized AP second moment vanishes for every superlinear polynomial
cutoff. Consequently any fixed real multiple, and any finite linear
combination of such terms, also vanishes at the same comparison scale.
These facts are useful when expanding the squared-error risk.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- A fixed coefficient does not change the negligibility scale of the
benchmark AP second moment. -/
theorem benchmarkAPSecondMoment_polynomial_scaled_tendsto_zero
    (p a : ℝ) (hp : 1 < p) :
    Filter.Tendsto
      (fun C : ℕ => a * ((C : ℝ) ^ (p - 1 / p) *
        benchmarkAPSecondMoment C (Nat.ceil ((C : ℝ) ^ p))))
      Filter.atTop (nhds 0) := by
  convert (benchmarkAPSecondMoment_polynomial_normalized_tendsto_zero p hp).const_mul a using 1
  simp

/-- Two fixed AP second-moment contributions can be combined without
changing their normalized vanishing limit. -/
theorem benchmarkAPSecondMoment_polynomial_two_coefficients_tendsto_zero
    (p a b : ℝ) (hp : 1 < p) :
    Filter.Tendsto
      (fun C : ℕ =>
        a * ((C : ℝ) ^ (p - 1 / p) *
          benchmarkAPSecondMoment C (Nat.ceil ((C : ℝ) ^ p))) +
        b * ((C : ℝ) ^ (p - 1 / p) *
          benchmarkAPSecondMoment C (Nat.ceil ((C : ℝ) ^ p))))
      Filter.atTop (nhds 0) := by
  convert (benchmarkAPSecondMoment_polynomial_scaled_tendsto_zero p a hp).add
    (benchmarkAPSecondMoment_polynomial_scaled_tendsto_zero p b hp) using 1
  simp

end
end NRRGProportionalCutoff
