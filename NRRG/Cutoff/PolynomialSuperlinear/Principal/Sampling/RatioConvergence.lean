import NRRG.Cutoff.PolynomialSuperlinear.Principal.Sampling.CeilingBounds

/-!
# Asymptotic equivalence of the polynomial ceiling cutoff

For every fixed positive exponent p, the integer cutoff ceil(C^p) is
asymptotically equivalent to the unrounded scale C^p. The proof derives
this from the exact ceiling error bound and a squeeze argument.
-/

namespace NRRGProportionalCutoff

open Filter
noncomputable section

/-- A positive polynomial power tends to infinity along natural cutoffs. -/
theorem polynomial_cutoff_power_tendsto_atTop (p : ℝ) (hp : 0 < p) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ p) atTop atTop := by
  exact (tendsto_rpow_atTop hp).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

/-- The reciprocal of the unrounded polynomial scale tends to zero. -/
theorem polynomial_cutoff_inverse_power_tendsto_zero (p : ℝ) (hp : 0 < p) :
    Tendsto (fun C : ℕ => 1 / (C : ℝ) ^ p) atTop (nhds 0) := by
  exact tendsto_const_nhds.div_atTop
    (polynomial_cutoff_power_tendsto_atTop p hp)

/-- The relative rounding error of the polynomial cutoff vanishes. -/
theorem polynomial_cutoff_relative_error_tendsto_zero (p : ℝ) (hp : 0 < p) :
    Tendsto
      (fun C : ℕ =>
        (Nat.ceil ((C : ℝ) ^ p) : ℝ) / (C : ℝ) ^ p - 1)
      atTop (nhds 0) := by
  apply Filter.Tendsto.squeeze' tendsto_const_nhds
    (polynomial_cutoff_inverse_power_tendsto_zero p hp)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with C hC
    exact (polynomial_cutoff_relative_error p C (by omega)).1
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with C hC
    exact le_of_lt (polynomial_cutoff_relative_error p C (by omega)).2

/-- The integer polynomial cutoff is asymptotically equivalent to C^p. -/
theorem polynomial_cutoff_ratio_tendsto_one (p : ℝ) (hp : 0 < p) :
    Tendsto
      (fun C : ℕ => (Nat.ceil ((C : ℝ) ^ p) : ℝ) / (C : ℝ) ^ p)
      atTop (nhds 1) := by
  have h := (polynomial_cutoff_relative_error_tendsto_zero p hp).const_add 1
  convert h using 1 <;> simp

end
end NRRGProportionalCutoff
