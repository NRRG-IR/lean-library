import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.LogIntegralComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Critical Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Quantitative normalized bounds at the critical exponent. -/
theorem principal_harmonic_log_normalized_bounds
    (K : ℕ) (hK : 2 ≤ K) :
    1 ≤ harmonic K 1 / Real.log (K : ℝ) ∧
      harmonic K 1 / Real.log (K : ℝ) ≤ 1 + 1 / Real.log (K : ℝ) := by
  have hK1 : 1 ≤ K := by omega
  have hpos : 1 < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
  have hlog : 0 < Real.log (K : ℝ) := Real.log_pos hpos
  have h := principal_harmonic_log_integral_sandwich K hK1
  have hm : Real.log (K : ℝ) ≤ Real.log ((K + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show K ≤ K + 1 by omega))
  constructor
  · apply (le_div_iff₀ hlog).2
    simpa only [one_mul] using hm.trans h.1
  · calc
      harmonic K 1 / Real.log (K : ℝ) ≤
          (1 + Real.log (K : ℝ)) / Real.log (K : ℝ) :=
        div_le_div_of_nonneg_right h.2 hlog.le
      _ = 1 + 1 / Real.log (K : ℝ) := by
        rw [add_div, div_self (ne_of_gt hlog)]
        ring

/-- Explicit error bound for critical harmonic normalization. -/
theorem principal_harmonic_log_normalized_error_bounds
    (K : ℕ) (hK : 2 ≤ K) :
    0 ≤ harmonic K 1 / Real.log (K : ℝ) - 1 ∧
      harmonic K 1 / Real.log (K : ℝ) - 1 ≤ 1 / Real.log (K : ℝ) := by
  obtain ⟨hl, hu⟩ := principal_harmonic_log_normalized_bounds K hK
  constructor <;> linarith

/-- Reciprocal logarithms vanish along natural cutoffs. -/
theorem principal_harmonic_inverse_log_tendsto_zero :
    Tendsto (fun K : ℕ => 1 / Real.log (K : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun K : ℕ => Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp h)

/-- Exact critical logarithmic harmonic asymptotic constant. -/
theorem principal_harmonic_critical_asymptotic :
    Tendsto (fun K : ℕ => harmonic K 1 / Real.log (K : ℝ)) atTop (𝓝 1) := by
  have hu : Tendsto (fun K : ℕ => 1 + 1 / Real.log (K : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add principal_harmonic_inverse_log_tendsto_zero :
      Tendsto (fun K : ℕ => (1 : ℝ) + 1 / Real.log (K : ℝ)) atTop (𝓝 (1 + 0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with K hK
    exact (principal_harmonic_log_normalized_bounds K hK).1
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with K hK
    exact (principal_harmonic_log_normalized_bounds K hK).2

end
end NRRGProportionalCutoff
