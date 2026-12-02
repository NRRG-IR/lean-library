import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.ReciprocalPowerUnitIntervalBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Reciprocal Power Unit Integral Bounds -/

namespace NRRGProportionalCutoff
noncomputable section

/-- Reciprocal powers are interval integrable on positive intervals. -/
theorem principal_reciprocal_power_interval_integrable
    (s a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => x ^ (-s)) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  exact (continuousAt_id.rpow continuousAt_const (Or.inl (ne_of_gt hxpos))).continuousWithinAt

/-- Integrating the endpoint comparisons over a unit interval. -/
theorem principal_reciprocal_power_unit_integral_bounds
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) ^ (-s) ≤
      (∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), x ^ (-s)) ∧
    (∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), x ^ (-s)) ≤
      ((n + 1 : ℕ) : ℝ) ^ (-s) := by
  let a : ℝ := ((n + 1 : ℕ) : ℝ)
  let b : ℝ := ((n + 2 : ℕ) : ℝ)
  change b ^ (-s) ≤ (∫ x in a..b, x ^ (-s)) ∧
    (∫ x in a..b, x ^ (-s)) ≤ a ^ (-s)
  have ha : 0 < a := by dsimp [a]; positivity
  have hlen : b - a = 1 := by
    dsimp [a, b]
    push_cast
    ring
  have hab : a ≤ b := by linarith
  have hf := principal_reciprocal_power_interval_integrable s a b ha hab
  have hl : IntervalIntegrable (fun _ : ℝ => b ^ (-s)) MeasureTheory.volume a b :=
    continuous_const.intervalIntegrable a b
  have hu : IntervalIntegrable (fun _ : ℝ => a ^ (-s)) MeasureTheory.volume a b :=
    continuous_const.intervalIntegrable a b
  have hlo := intervalIntegral.integral_mono_on hab hl hf
    (principal_reciprocal_power_unit_interval_lower s hs n)
  have hhi := intervalIntegral.integral_mono_on hab hf hu
    (principal_reciprocal_power_unit_interval_upper s hs n)
  constructor
  · simpa [intervalIntegral.integral_const, hlen] using hlo
  · simpa [intervalIntegral.integral_const, hlen] using hhi

end
end NRRGProportionalCutoff
