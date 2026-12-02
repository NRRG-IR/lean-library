import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.SubcriticalAsymptotics

/-! # Log Integral Comparison -/

namespace NRRGProportionalCutoff
noncomputable section

/-- Exact integral at the critical exponent on positive intervals. -/
theorem principal_reciprocal_log_integral_identity
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, x ^ (-(1 : ℝ))) = Real.log b - Real.log a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [show (fun x : ℝ => x ^ (-(1 : ℝ))) = (fun x : ℝ => x⁻¹) by
    funext x
    exact Real.rpow_neg_one x]
  rw [integral_inv_of_pos ha hb, Real.log_div (ne_of_gt hb) (ne_of_gt ha)]

/-- The logarithmic antiderivative satisfies both endpoint comparisons. -/
theorem principal_log_antiderivative_step_bounds (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) ^ (-(1 : ℝ)) ≤
      Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) ∧
    Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
  have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hab : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n + 1 ≤ n + 2 by omega)
  have h := principal_reciprocal_power_unit_integral_bounds 1 (by norm_num) n
  rw [principal_reciprocal_log_integral_identity _ _ ha hab] at h
  exact h

/-- Unconditional sharp logarithmic sandwich for the critical harmonic sum. -/
theorem principal_harmonic_log_integral_sandwich
    (K : ℕ) (hK : 1 ≤ K) :
    Real.log ((K + 1 : ℕ) : ℝ) ≤ harmonic K 1 ∧
      harmonic K 1 ≤ 1 + Real.log (K : ℝ) := by
  have h := principal_harmonic_integral_comparison_of_steps
    1 (fun n : ℕ => Real.log (n : ℝ))
    (fun n => (principal_log_antiderivative_step_bounds n).2)
    (fun n => (principal_log_antiderivative_step_bounds n).1) K hK
  simpa using h

end
end NRRGProportionalCutoff
