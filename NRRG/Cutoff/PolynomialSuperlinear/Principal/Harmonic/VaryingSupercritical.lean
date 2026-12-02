import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.VaryingSubcritical

/-! # Varying Supercritical -/

open Filter
open scoped Topology BigOperators

namespace NRRGProportionalCutoff
noncomputable section

/-- A finite harmonic head is continuous in its exponent. -/
theorem principal_harmonic_continuous_exponent (K : ℕ) :
    Continuous (fun s : ℝ => harmonic K s) := by
  induction K with
  | zero => simpa [harmonic] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | succ n ih =>
      have hw : Continuous (fun s : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-s)) := by
        apply continuous_iff_continuousAt.mpr
        intro a
        exact continuousAt_const.rpow continuousAt_id.neg
          (Or.inl (by positivity))
      simpa only [Nat.succ_eq_add_one, principal_harmonic_succ, Pi.add_def] using ih.add hw

/-- Uniform finite-tail bound for exponents bounded below by b > 1. -/
theorem principal_harmonic_uniform_supercritical_tail
    (b s : ℝ) (hb : 1 < b) (hbs : b ≤ s)
    (N K : ℕ) (hN : 1 ≤ N) (hNK : N ≤ K) :
    0 ≤ harmonic K s - harmonic N s ∧
    harmonic K s - harmonic N s ≤ (N : ℝ) ^ (1 - b) / (b - 1) := by
  have hs : 1 < s := lt_of_lt_of_le hb hbs
  have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpow : (N : ℝ) ^ (1 - s) ≤ (N : ℝ) ^ (1 - b) :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have htail := (principal_harmonic_supercritical_finite_tail_bounds s hs N K hN hNK).2
  have hk : 0 ≤ (K : ℝ) ^ (1 - s) := Real.rpow_nonneg (by positivity) _
  constructor
  · exact sub_nonneg.mpr (principal_harmonic_mono_cutoff s hNK)
  · calc
      harmonic K s - harmonic N s ≤
          ((N : ℝ) ^ (1 - s) - (K : ℝ) ^ (1 - s)) / (s - 1) := htail
      _ ≤ (N : ℝ) ^ (1 - b) / (s - 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (N : ℝ) ^ (1 - b) / (b - 1) := by
        apply (div_le_div_iff₀ (show 0 < s - 1 by linarith)
          (show 0 < b - 1 by linarith)).2
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by positivity) _)

/-- Moving supercritical exponents and arbitrary divergent cutoffs. -/
theorem principal_harmonic_varying_supercritical_tendsto_realZeta
    (k : ℕ → ℕ) (s : ℕ → ℝ) (a : ℝ) (ha : 1 < a)
    (hk : Tendsto k atTop atTop) (hs : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun C : ℕ => harmonic (k C) (s C)) atTop (𝓝 (realZeta a)) := by
  let b : ℝ := (1 + a) / 2
  have hb : 1 < b := by dsimp [b]; linarith
  have hba : b < a := by dsimp [b]; linarith
  have hpow := (principal_harmonic_supercritical_power_tendsto_zero b hb).div_const (b - 1)
  have hzero : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - b) / (b - 1)) atTop (𝓝 0) := by
    simpa only [zero_div] using hpow
  have hz := principal_harmonic_supercritical_tendsto_realZeta a ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall : 0 < ε / 3 := by linarith
  have htail : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - b) / (b - 1) < ε / 3 :=
    hzero.eventually (Iio_mem_nhds hsmall)
  have hhead : ∀ᶠ N : ℕ in atTop, dist (harmonic N a) (realZeta a) < ε / 3 :=
    Metric.tendsto_nhds.mp hz (ε / 3) hsmall
  have hex : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧
      (N : ℝ) ^ (1 - b) / (b - 1) < ε / 3 ∧
      dist (harmonic N a) (realZeta a) < ε / 3 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), htail, hhead] with N hn ht hh
    exact ⟨hn, ht, hh⟩
  obtain ⟨N, hN, ht, hh⟩ := hex.exists
  have hfinite : Tendsto (fun C : ℕ => harmonic N (s C)) atTop (𝓝 (harmonic N a)) :=
    ((principal_harmonic_continuous_exponent N).continuousAt.tendsto).comp hs
  have hclose := Metric.tendsto_nhds.mp hfinite (ε / 3) hsmall
  have hsb : ∀ᶠ C : ℕ in atTop, b < s C := hs.eventually (Ioi_mem_nhds hba)
  filter_upwards [(tendsto_atTop.mp hk) N, hsb, hclose] with C hNC hbc hcl
  obtain ⟨hl, hu⟩ := principal_harmonic_uniform_supercritical_tail b (s C) hb hbc.le N (k C) hN hNC
  have hd : dist (harmonic (k C) (s C)) (harmonic N (s C)) < ε / 3 := by
    rw [Real.dist_eq, abs_of_nonneg hl]
    exact lt_of_le_of_lt hu ht
  calc
    dist (harmonic (k C) (s C)) (realZeta a) ≤
        dist (harmonic (k C) (s C)) (harmonic N (s C)) +
          dist (harmonic N (s C)) (realZeta a) := dist_triangle _ _ _
    _ ≤ dist (harmonic (k C) (s C)) (harmonic N (s C)) +
        (dist (harmonic N (s C)) (harmonic N a) + dist (harmonic N a) (realZeta a)) := by
      linarith [dist_triangle (harmonic N (s C)) (harmonic N a) (realZeta a)]
    _ < ε := by linarith

end
end NRRGProportionalCutoff
