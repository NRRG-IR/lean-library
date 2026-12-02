import NRRG.Cutoff.PolynomialSuperlinear.Principal.Equilibrium.FixedExponentRelativeSuperiority

/-! # Varying Subcritical -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Uniform normalized harmonic deficit away from the critical exponent. -/
theorem principal_harmonic_uniform_subcritical_deficit
    (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) (hgap : δ ≤ 1 - s)
    (K : ℕ) (hK : 1 ≤ K) :
    0 ≤ 1 - (1 - s) * harmonic K s / (K : ℝ) ^ (1 - s) ∧
    1 - (1 - s) * harmonic K s / (K : ℝ) ^ (1 - s) ≤
      1 / (K : ℝ) ^ δ := by
  have hs1 : s < 1 := by linarith
  have hk : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hk0 : (0 : ℝ) < (K : ℝ) := by linarith
  have h := principal_harmonic_normalized_deficit_bounds s hs hs1 K hK
  have hp : (K : ℝ) ^ δ ≤ (K : ℝ) ^ (1 - s) :=
    Real.rpow_le_rpow_of_exponent_le hk hgap
  have hi := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hk0 δ) hp
  exact ⟨le_trans (by positivity) h.1, h.2.trans hi⟩

/-- Moving exponents uniformly separated from one have normalized harmonic limit one. -/
theorem principal_harmonic_varying_subcritical_normalized
    (k : ℕ → ℕ) (s : ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hk : Tendsto k atTop atTop)
    (hs : ∀ᶠ C in atTop, 0 ≤ s C ∧ δ ≤ 1 - s C) :
    Tendsto (fun C => (1 - s C) * harmonic (k C) (s C) /
      (k C : ℝ) ^ (1 - s C)) atTop (𝓝 1) := by
  have hz : Tendsto (fun C => 1 / (k C : ℝ) ^ δ) atTop (𝓝 0) := by
    have hp : Tendsto (fun K : ℕ => (K : ℝ) ^ δ) atTop atTop :=
      (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (hp.comp hk))
  have hl : Tendsto (fun C => (1 : ℝ) - 1 / (k C : ℝ) ^ δ) atTop (𝓝 1) := by
    simpa only [Pi.sub_def, sub_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hz)
  have hk1 : ∀ᶠ C in atTop, 1 ≤ k C := (tendsto_atTop.1 hk) 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [hs, hk1] with C hC hK
    have h := principal_harmonic_uniform_subcritical_deficit (s C) δ hC.1 hδ hC.2 (k C) hK
    linarith [h.2]
  · filter_upwards [hs, hk1] with C hC hK
    have h := principal_harmonic_uniform_subcritical_deficit (s C) δ hC.1 hδ hC.2 (k C) hK
    linarith [h.1]

/-- Subcritical asymptotics along arbitrary convergent interior exponent sequences. -/
theorem principal_harmonic_varying_subcritical_asymptotic
    (k : ℕ → ℕ) (s : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : Tendsto k atTop atTop) (hs : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun C => harmonic (k C) (s C) /
      (k C : ℝ) ^ (1 - s C)) atTop (𝓝 (1 / (1 - a))) := by
  let δ : ℝ := (1 - a) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlo : ∀ᶠ C in atTop, 0 < s C := hs.eventually (Ioi_mem_nhds ha)
  have hhi : ∀ᶠ C in atTop, s C < 1 - δ :=
    hs.eventually (Iio_mem_nhds (show a < 1 - δ by dsimp [δ]; linarith))
  have he : ∀ᶠ C in atTop, 0 ≤ s C ∧ δ ≤ 1 - s C := by
    filter_upwards [hlo, hhi] with C hL hU
    exact ⟨le_of_lt hL, by linarith⟩
  have hn := principal_harmonic_varying_subcritical_normalized k s δ hδ hk he
  have hd : Tendsto (fun C => 1 - s C) atTop (𝓝 (1 - a)) := by
    simpa only [Pi.sub_def] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hs)
  have hq := hn.div hd (show 1 - a ≠ 0 by linarith)
  apply Filter.Tendsto.congr' _ hq
  filter_upwards [he] with C hC
  change (1 - s C) * harmonic (k C) (s C) / (k C : ℝ) ^ (1 - s C) /
      (1 - s C) = harmonic (k C) (s C) / (k C : ℝ) ^ (1 - s C)
  have hne : 1 - s C ≠ 0 := by linarith [hC.2]
  calc
    _ = (harmonic (k C) (s C) / (k C : ℝ) ^ (1 - s C) * (1 - s C)) / (1 - s C) := by ring
    _ = _ := mul_div_cancel_right₀ _ hne

end
end NRRGProportionalCutoff
