import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.PowerAntiderivativeMonotonicity

/-!
# Real reciprocal-power monotonicity

The continuous integrand `x ↦ x ^ (-s)` is antitone on the positive
real axis for `s ≥ 0`. This is the monotonicity input for the
adjacent-interval integral comparison.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- Reciprocal power weights decrease on the positive real axis. -/
theorem principal_real_reciprocal_power_antitone
    {s x y : ℝ} (hs : 0 ≤ s) (hx : 0 < x) (hxy : x ≤ y) :
    y ^ (-s) ≤ x ^ (-s) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hpow : x ^ s ≤ y ^ s :=
    Real.rpow_le_rpow (le_of_lt hx) hxy hs
  have hxp : 0 < x ^ s := Real.rpow_pos_of_pos hx _
  have hyp : 0 < y ^ s := Real.rpow_pos_of_pos hy _
  have hinv : (y ^ s)⁻¹ ≤ (x ^ s)⁻¹ := by
    have hdiv : (1 : ℝ) / (y ^ s) ≤ (1 : ℝ) / (x ^ s) := by
      apply (div_le_div_iff₀ hyp hxp).2
      simpa only [one_mul] using hpow
    simpa only [one_div] using hdiv
  rw [Real.rpow_neg (le_of_lt hy), Real.rpow_neg (le_of_lt hx)]
  exact hinv

/-- The integrand is antitone on the strictly positive real numbers. -/
theorem principal_real_reciprocal_power_antitoneOn
    {s : ℝ} (hs : 0 ≤ s) :
    AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  exact principal_real_reciprocal_power_antitone hs hx hxy

/-- Each reciprocal-power weight lies between the endpoint weights
of any positive real interval. -/
theorem principal_real_reciprocal_power_interval_bounds
    {s a x b : ℝ} (hs : 0 ≤ s) (ha : 0 < a)
    (hax : a ≤ x) (hxb : x ≤ b) :
    b ^ (-s) ≤ x ^ (-s) ∧ x ^ (-s) ≤ a ^ (-s) := by
  constructor
  · exact principal_real_reciprocal_power_antitone hs
      (lt_of_lt_of_le ha hax) hxb
  · exact principal_real_reciprocal_power_antitone hs ha hax

end
end NRRGProportionalCutoff
