import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.RealReciprocalPowerAntitone

/-!
# Unit-interval reciprocal-power bounds

The endpoint bounds are now specialized to every rank interval
`[n+1,n+2]`. These are unconditional and provide the pointwise
comparison required for the subsequent integral monotonicity argument.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The reciprocal-power integrand is bounded by its endpoint values
throughout each positive unit interval. -/
theorem principal_reciprocal_power_unit_interval_bounds
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (x : ℝ)
    (hleft : ((n + 1 : ℕ) : ℝ) ≤ x)
    (hright : x ≤ ((n + 2 : ℕ) : ℝ)) :
    ((n + 2 : ℕ) : ℝ) ^ (-s) ≤ x ^ (-s) ∧
      x ^ (-s) ≤ ((n + 1 : ℕ) : ℝ) ^ (-s) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_pos n)
  exact principal_real_reciprocal_power_interval_bounds
    hs hpos hleft hright

/-- Lower endpoint comparison, stated in a form convenient for
interval-integral monotonicity. -/
theorem principal_reciprocal_power_unit_interval_lower
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    ∀ x ∈ Set.Icc (((n + 1 : ℕ) : ℝ)) (((n + 2 : ℕ) : ℝ)),
      ((n + 2 : ℕ) : ℝ) ^ (-s) ≤ x ^ (-s) := by
  intro x hx
  exact (principal_reciprocal_power_unit_interval_bounds
    s hs n x hx.1 hx.2).1

/-- Upper endpoint comparison, stated in a form convenient for
interval-integral monotonicity. -/
theorem principal_reciprocal_power_unit_interval_upper
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    ∀ x ∈ Set.Icc (((n + 1 : ℕ) : ℝ)) (((n + 2 : ℕ) : ℝ)),
      x ^ (-s) ≤ ((n + 1 : ℕ) : ℝ) ^ (-s) := by
  intro x hx
  exact (principal_reciprocal_power_unit_interval_bounds
    s hs n x hx.1 hx.2).2

end
end NRRGProportionalCutoff
