import NRRG.Calibration.Feasible.Surplus.RefinedAmplitude

/-! Collection I — Phase III.5F.4D.2B: uniform fixed-surplus amplitude. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

theorem feasibleSurplusTail_scaled_anti (C d : ℕ) (hC : 0 < C) :
    Antitone (fun s : ℝ => (harmonic (C+d) s - harmonic C s) / (C : ℝ)^(-s)) := by
  intro s t hst
  have hc : 0 < (C : ℝ) := by exact_mod_cast hC
  induction d with
  | zero => simp
  | succ d ih =>
    have hd : 0 < (C : ℝ)+(d : ℝ)+1 := by positivity
    have hb : 1 ≤ ((C : ℝ)+(d : ℝ)+1)/(C : ℝ) := by
      apply (le_div_iff₀ hc).2
      linarith [Nat.cast_nonneg (α := ℝ) d]
    have he (u : ℝ) :
        (harmonic (C+d.succ) u - harmonic C u)/(C : ℝ)^(-u) =
        (harmonic (C+d) u - harmonic C u)/(C : ℝ)^(-u) +
          (((C : ℝ)+(d : ℝ)+1)/(C : ℝ))^(-u) := by
      rw [show C+d.succ = C+d+1 by omega, feasibleEuler_harmonic_succ,
        Real.div_rpow hd.le hc.le]
      push_cast
      ring
    change (harmonic (C+d.succ) t - harmonic C t)/(C : ℝ)^(-t) ≤
      (harmonic (C+d.succ) s - harmonic C s)/(C : ℝ)^(-s)
    rw [he t, he s]
    exact add_le_add ih (Real.rpow_le_rpow_of_exponent_le hb (by linarith))

theorem feasibleSurplusTail_scaled_uniform (d : ℕ) (a b : ℝ) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ C ≥ N, ∀ s : ℝ, a ≤ s → s ≤ b →
      |(harmonic (C+d) s - harmonic C s)/(C : ℝ)^(-s) - (d : ℝ)| < e := by
  intro e he
  obtain ⟨Na, ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1
      (feasibleSurplusTail_scaled d a) e he)
  obtain ⟨Nb, hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1
      (feasibleSurplusTail_scaled d b) e he)
  refine ⟨max 1 (max Na Nb), ?_⟩
  intro C hC s hs ht
  have hpos : 0 < C := by omega
  have h1 := ha C (by omega)
  have h2 := hb C (by omega)
  rw [Real.dist_eq] at h1 h2
  have hm := feasibleSurplusTail_scaled_anti C d hpos
  exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp h2).1 (sub_le_sub_right (hm ht) _),
    lt_of_le_of_lt (sub_le_sub_right (hm hs) _) (abs_lt.mp h1).2⟩

theorem feasibleSurplusAmplitude_refined_uniform (d : ℕ) {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ C ≥ N, ∀ s : ℝ, a ≤ s → s ≤ b →
      |(C : ℝ)*(harmonic (C+d) s / harmonic C s - 1) - (d : ℝ)*(1-s)| < e := by
  intro e he
  let l : ℝ := 1/(1-a)
  have ha : a < 1 := lt_of_le_of_lt hab hb
  have hl : 0 < l := by dsimp [l]; positivity
  let q : ℝ := min (l/2) (e*l/(4*(1+(d : ℝ)*(1-a))))
  have hq : 0 < q := by dsimp [q]; apply lt_min <;> positivity
  obtain ⟨Nt, ht⟩ := feasibleSurplusTail_scaled_uniform d a b q hq
  obtain ⟨Nh, hh⟩ := feasibleHarmonic_scaled_uniform hb q hq
  refine ⟨max Nt (Nh+1), ?_⟩
  intro C hC s hs hs'
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hp : 0 < harmonic C s := by
    rw [harmonic_eq_powerSum]
    exact powerSum_pos (by omega) s
  let X := harmonic C s / (C : ℝ)^(1-s)
  let Y := (harmonic (C+d) s - harmonic C s)/(C : ℝ)^(-s)
  have hX : |X-1/(1-s)| < q := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : C ≠ 0)
    simpa only [X, Nat.cast_succ] using hh n (by omega) s hs'
  have hY : |Y-(d : ℝ)| < q := ht C (by omega) s hs hs'
  have hss : 0 < 1-s := by linarith
  have hlow : l ≤ 1/(1-s) := by
    dsimp [l]
    apply (div_le_div_iff₀ (by linarith : 0 < 1-a) hss).2
    linarith
  have hxl : l/2 < X := by
    have := abs_lt.mp hX
    have hq' : q ≤ l/2 := min_le_left _ _
    linarith
  have hxpos : 0 < X := by linarith
  have heq : (C : ℝ)*(harmonic (C+d) s / harmonic C s - 1) = Y/X := by
    dsimp [Y, X]
    rw [show 1-s = 1+(-s) by ring, Real.rpow_add hc, Real.rpow_one]
    field_simp [hc.ne', hp.ne', (Real.rpow_pos_of_pos hc (-s)).ne']
  rw [heq]
  have hid : Y/X-(d : ℝ)*(1-s) =
      ((Y-(d : ℝ))-(d : ℝ)*(1-s)*(X-1/(1-s)))/X := by
    field_simp [hxpos.ne', hss.ne']
    ring
  rw [hid, abs_div, abs_of_pos hxpos]
  apply (div_lt_iff₀ hxpos).2
  have hd : 0 ≤ (d : ℝ)*(1-s) := by positivity
  have hdm : (d : ℝ)*(1-s) ≤ (d : ℝ)*(1-a) := by gcongr
  have hq'' : q ≤ e*l/(4*(1+(d : ℝ)*(1-a))) := min_le_right _ _
  have hden : 0 < 4*(1+(d : ℝ)*(1-a)) := by positivity
  have hprod := (le_div_iff₀ hden).1 hq''
  calc
    _ ≤ |Y-(d : ℝ)| + |(d : ℝ)*(1-s)*(X-1/(1-s))| := abs_sub _ _
    _ ≤ q + (d : ℝ)*(1-a)*q := by
      rw [abs_mul, abs_of_nonneg hd]
      exact add_le_add hY.le (mul_le_mul hdm hX.le (abs_nonneg _) (by positivity))
    _ < e*X := by nlinarith [mul_pos he hl, mul_pos he (sub_pos.mpr hxl)]

end
end NRRGProportionalCutoff
