import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.AmplificationSupercritical
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Sampling.SparseCutoffRatio

/-! # Amplification Supercritical Rate -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- The normalized tail at a relatively faster cutoff vanishes. -/
theorem principal_harmonic_supercritical_scaled_cutoff_tail
    (s : ℝ) (hs : 1 < s) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop)
    (hr : Tendsto (fun C : ℕ => (C : ℝ) / (k C : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (s - 1) *
      (realZeta s - harmonic (k C) s)) atTop (𝓝 0) := by
  have hc : ContinuousAt (fun x : ℝ => x ^ (s - 1)) 0 :=
    continuousAt_id.rpow continuousAt_const (Or.inr (by linarith))
  have hpow : Tendsto (fun C : ℕ => ((C : ℝ) / (k C : ℝ)) ^ (s - 1))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow (show s - 1 ≠ 0 by linarith)] using
      hc.tendsto.comp hr
  have ht := (principal_harmonic_supercritical_zeta_tail_asymptotic s hs).comp hk
  have hm := hpow.mul ht
  rw [zero_mul] at hm
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [(tendsto_atTop.1 hk) (1 : ℕ)] with C hC
  have hpos : 0 < (k C : ℝ) := by exact_mod_cast (show 0 < k C by omega)
  have hne := ne_of_gt (Real.rpow_pos_of_pos hpos (s - 1))
  change ((C : ℝ) / (k C : ℝ)) ^ (s - 1) *
      ((k C : ℝ) ^ (s - 1) * (realZeta s - harmonic (k C) s)) = _
  rw [Real.div_rpow (by positivity : 0 ≤ (C : ℝ)) hpos.le]
  field_simp [hne]

/-- First-order amplification for any divergent cutoff with vanishing relative density. -/
theorem principal_harmonic_amplification_supercritical_rate_general
    (s : ℝ) (hs : 1 < s) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop)
    (hr : Tendsto (fun C : ℕ => (C : ℝ) / (k C : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (s - 1) *
      (harmonic (k C) s / harmonic C s - 1))
      atTop (𝓝 (1 / ((s - 1) * realZeta s))) := by
  have ha := principal_harmonic_supercritical_zeta_tail_asymptotic s hs
  have hb := principal_harmonic_supercritical_scaled_cutoff_tail s hs k hk hr
  have hd := principal_harmonic_supercritical_tendsto_realZeta s hs
  have hz : 0 < realZeta s := by
    linarith [principal_concentration_realZeta_one_le s hs]
  have hn := ha.sub hb
  rw [sub_zero] at hn
  have hlim := hn.div hd (ne_of_gt hz)
  rw [div_div] at hlim
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  have hh := ne_of_gt (principal_harmonic_pos C s hC)
  change ((C : ℝ) ^ (s - 1) * (realZeta s - harmonic C s) -
      (C : ℝ) ^ (s - 1) * (realZeta s - harmonic (k C) s)) / harmonic C s = _
  field_simp [hh]; ring

/-- Exact first-order rate for polynomial-superlinear harmonic amplification. -/
theorem principal_harmonic_amplification_supercritical_rate
    (p s : ℝ) (hp : 1 < p) (hs : 1 < s) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (s - 1) *
      (harmonic (Nat.ceil ((C : ℝ) ^ p)) s / harmonic C s - 1))
      atTop (𝓝 (1 / ((s - 1) * realZeta s))) := by
  exact principal_harmonic_amplification_supercritical_rate_general s hs
    (fun C : ℕ => Nat.ceil ((C : ℝ) ^ p))
    (principal_polynomial_cutoff_tendsto_atTop p (by linarith))
    (polynomial_superlinear_sampling_density_tendsto_zero p hp)

end
end NRRGProportionalCutoff
