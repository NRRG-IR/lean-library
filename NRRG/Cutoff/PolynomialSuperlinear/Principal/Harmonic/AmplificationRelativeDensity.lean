import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.AmplificationSupercriticalRate

/-! # Amplification Relative Density -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- The normalized cutoff tail at finite relative density. -/
theorem principal_harmonic_supercritical_scaled_cutoff_tail_density
    (s : ℝ) (hs : 1 < s) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop)
    (ρ : ℝ)
    (hr : Tendsto (fun C : ℕ => (C : ℝ) / (k C : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (s - 1) *
      (realZeta s - harmonic (k C) s)) atTop (𝓝 (ρ ^ (s - 1) / (s - 1))) := by
  have hc : ContinuousAt (fun x : ℝ => x ^ (s - 1)) ρ :=
    continuousAt_id.rpow continuousAt_const (Or.inr (by linarith))
  have hpow : Tendsto (fun C : ℕ => ((C : ℝ) / (k C : ℝ)) ^ (s - 1))
      atTop (𝓝 (ρ ^ (s - 1))) := by
    simpa only [Function.comp_def] using
      hc.tendsto.comp hr
  have ht := (principal_harmonic_supercritical_zeta_tail_asymptotic s hs).comp hk
  have hm := hpow.mul ht
  rw [mul_one_div] at hm
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [(tendsto_atTop.1 hk) (1 : ℕ)] with C hC
  have hpos : 0 < (k C : ℝ) := by exact_mod_cast (show 0 < k C by omega)
  have hne := ne_of_gt (Real.rpow_pos_of_pos hpos (s - 1))
  change ((C : ℝ) / (k C : ℝ)) ^ (s - 1) *
      ((k C : ℝ) ^ (s - 1) * (realZeta s - harmonic (k C) s)) = _
  rw [Real.div_rpow (by positivity : 0 ≤ (C : ℝ)) hpos.le]
  field_simp [hne]

/-- First-order amplification for any divergent cutoff with finite relative density. -/
theorem principal_harmonic_amplification_supercritical_rate_density
    (s : ℝ) (hs : 1 < s) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop)
    (ρ : ℝ)
    (hr : Tendsto (fun C : ℕ => (C : ℝ) / (k C : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (s - 1) *
      (harmonic (k C) s / harmonic C s - 1))
      atTop (𝓝 ((1 - ρ ^ (s - 1)) / ((s - 1) * realZeta s))) := by
  have ha := principal_harmonic_supercritical_zeta_tail_asymptotic s hs
  have hb := principal_harmonic_supercritical_scaled_cutoff_tail_density s hs k hk ρ hr
  have hd := principal_harmonic_supercritical_tendsto_realZeta s hs
  have hz : 0 < realZeta s := by
    linarith [principal_concentration_realZeta_one_le s hs]
  have hn := ha.sub hb
  rw [← sub_div] at hn
  have hlim := hn.div hd (ne_of_gt hz)
  rw [div_div] at hlim
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  have hh := ne_of_gt (principal_harmonic_pos C s hC)
  change ((C : ℝ) ^ (s - 1) * (realZeta s - harmonic C s) -
      (C : ℝ) ^ (s - 1) * (realZeta s - harmonic (k C) s)) / harmonic C s = _
  field_simp [hh]; ring

end
end NRRGProportionalCutoff
