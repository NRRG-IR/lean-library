import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.VaryingSupercritical

/-! # Varying Amplification -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Ceiling correction remains asymptotically neutral for convergent moving exponents. -/
theorem principal_polynomial_cutoff_varying_power_ratio
    (p : ℝ) (hp : 0 < p) (u : ℕ → ℝ) (b : ℝ)
    (hu : Tendsto u atTop (𝓝 b)) :
    Tendsto (fun C : ℕ =>
      ((Nat.ceil ((C : ℝ) ^ p) : ℝ) / (C : ℝ) ^ p) ^ (u C))
      atTop (𝓝 1) := by
  have hr := polynomial_cutoff_ratio_tendsto_one p hp
  have hcont : ContinuousAt (fun x : ℝ × ℝ => x.1 ^ x.2) (1, b) :=
    continuousAt_fst.rpow continuousAt_snd (Or.inl (by norm_num))
  simpa [Function.comp_def] using
    hcont.tendsto.comp (hr.prodMk_nhds hu)

/-- Moving-exponent amplification, with the exponent retained in the normalization. -/
theorem principal_harmonic_varying_amplification_subcritical
    (p : ℝ) (hp : 0 < p) (s : ℕ → ℝ) (a : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hs : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun C : ℕ => harmonic (Nat.ceil ((C : ℝ) ^ p)) (s C) /
      ((C : ℝ) ^ ((p - 1) * (1 - s C)) * harmonic C (s C)))
      atTop (𝓝 1) := by
  have hn := principal_harmonic_varying_subcritical_asymptotic
    (fun C : ℕ => Nat.ceil ((C : ℝ) ^ p)) s a ha ha1
    (principal_polynomial_cutoff_tendsto_atTop p hp) hs
  have hd := principal_harmonic_varying_subcritical_asymptotic
    (fun C : ℕ => C) s a ha ha1 tendsto_id hs
  have hpos : 0 < 1 / (1 - a) := div_pos (by norm_num) (by linarith)
  have hq := hn.div hd (ne_of_gt hpos)
  rw [div_self (ne_of_gt hpos)] at hq
  have hu : Tendsto (fun C : ℕ => 1 - s C) atTop (𝓝 (1 - a)) := by
    simpa only [Pi.sub_def] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hs)
  have hr := principal_polynomial_cutoff_varying_power_ratio p hp
    (fun C => 1 - s C) (1 - a) hu
  have hm := hq.mul hr
  rw [mul_one] at hm
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  exact principal_harmonic_amplification_normalization p (s C) C hC

end
end NRRGProportionalCutoff
