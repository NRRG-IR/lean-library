import NRRG.Cutoff.PolynomialSuperlinear.Principal.Concentration.SupercriticalAsymptotics
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Sampling.RatioConvergence

/-! # Amplification Subcritical -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- The rounded polynomial cutoff escapes every finite natural bound. -/
theorem principal_polynomial_cutoff_tendsto_atTop (p : ℝ) (hp : 0 < p) :
    Tendsto (fun C : ℕ => Nat.ceil ((C : ℝ) ^ p)) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [(tendsto_atTop.1 (polynomial_cutoff_power_tendsto_atTop p hp)) (n : ℝ)] with C hC
  exact_mod_cast (hC.trans (Nat.le_ceil ((C : ℝ) ^ p)))

/-- Exact amplification decomposition, independent of the exponent regime. -/
theorem principal_harmonic_amplification_normalization
    (p s : ℝ) (C : ℕ) (hC : 1 ≤ C) :
    let K := Nat.ceil ((C : ℝ) ^ p)
    (harmonic K s / (K : ℝ) ^ (1 - s)) /
        (harmonic C s / (C : ℝ) ^ (1 - s)) *
        ((K : ℝ) / (C : ℝ) ^ p) ^ (1 - s) =
      harmonic K s / ((C : ℝ) ^ ((p - 1) * (1 - s)) * harmonic C s) := by
  dsimp only
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hk : 0 < (Nat.ceil ((C : ℝ) ^ p) : ℝ) :=
    (Real.rpow_pos_of_pos hc p).trans_le (Nat.le_ceil _)
  have hh := principal_harmonic_pos C s hC
  have ha := Real.rpow_pos_of_pos hc (1 - s)
  have hb := Real.rpow_pos_of_pos hc ((p - 1) * (1 - s))
  have hd := Real.rpow_pos_of_pos hk (1 - s)
  have he : (C : ℝ) ^ (p * (1 - s)) =
      (C : ℝ) ^ ((p - 1) * (1 - s)) * (C : ℝ) ^ (1 - s) := by
    rw [← Real.rpow_add hc]
    congr 1; ring
  rw [Real.div_rpow hk.le (Real.rpow_nonneg hc.le p), ← Real.rpow_mul hc.le, he]
  field_simp [ne_of_gt hh, ne_of_gt ha, ne_of_gt hb, ne_of_gt hd]

/-- Exact subcritical amplification under a positive polynomial cutoff. -/
theorem principal_harmonic_amplification_subcritical_asymptotic
    (p s : ℝ) (hp : 0 < p) (hs : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun C : ℕ => harmonic (Nat.ceil ((C : ℝ) ^ p)) s /
      ((C : ℝ) ^ ((p - 1) * (1 - s)) * harmonic C s)) atTop (𝓝 1) := by
  have h := principal_harmonic_subcritical_asymptotic s hs hs1
  have hn := h.comp (principal_polynomial_cutoff_tendsto_atTop p hp)
  have hpos : 0 < 1 / (1 - s) := div_pos (by norm_num) (by linarith)
  have hq := hn.div h (ne_of_gt hpos)
  rw [div_self (ne_of_gt hpos)] at hq
  have hcont : ContinuousAt (fun x : ℝ => x ^ (1 - s)) 1 :=
    continuousAt_id.rpow continuousAt_const (Or.inl (by norm_num))
  have hr := hcont.tendsto.comp (polynomial_cutoff_ratio_tendsto_one p hp)
  have hr' : Tendsto (fun C : ℕ =>
      ((Nat.ceil ((C : ℝ) ^ p) : ℝ) / (C : ℝ) ^ p) ^ (1 - s)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using hr
  have hlim := hq.mul hr'
  rw [mul_one] at hlim
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  exact principal_harmonic_amplification_normalization p s C hC

end
end NRRGProportionalCutoff
