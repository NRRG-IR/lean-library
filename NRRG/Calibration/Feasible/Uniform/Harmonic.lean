import NRRG.Calibration.Feasible.Refined.EffectiveRank

/-! Collection I — Phase III.5F.4B.1: uniform normalized harmonic asymptotics. -/
namespace NRRGProportionalCutoff
open Filter
open scoped BigOperators Topology
noncomputable section

theorem feasibleHarmonic_scaled_error (n : ℕ) {s : ℝ} (hs : s < 1) :
    |harmonic (n + 1) s / ((n : ℝ) + 1) ^ (1-s) - 1 / (1-s)| ≤
      (1 + 1 / (1-s)) / ((n : ℝ) + 1) ^ (1-s) + 1 / ((n : ℝ) + 1) := by
  let x : ℝ := (n : ℝ) + 1
  let p : ℝ := x ^ (1-s)
  have hx : 0 < x := by dsimp [x]; positivity
  have hp : 0 < p := Real.rpow_pos_of_pos hx _
  have hd : 0 < 1-s := by linarith
  have hstep : harmonic (n+1) s = harmonic n s + x ^ (-s) :=
    feasibleEuler_harmonic_succ n s
  have ht : x ^ (-s) / p = 1 / x := by
    dsimp [p]
    rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
    rw [show -s + -(1-s) = (-1 : ℝ) by ring, Real.rpow_neg_one, one_div]
  have hbase : harmonic n s = partialPower n s := by
    rw [harmonic_eq_powerSum]
    rfl
  have hsucc : harmonic (n+1) s = partialPower (n+1) s := by
    rw [harmonic_eq_powerSum]
    rfl
  have hi : ((p-1)/(1-s))/p = 1/(1-s) - (1/(1-s))/p := by
    field_simp [hp.ne', hd.ne']
  have hlo : (p-1)/(1-s) ≤ harmonic (n+1) s := by
    rcases lt_or_ge s 0 with h | h
    · rw [hsucc]
      exact (partialPower_negative_bounds n h).2
    · rw [hstep, hbase]
      exact le_trans (partialPower_bounds n h hs).1
        (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
  have hup : harmonic (n+1) s / p ≤
      1/(1-s) - (1/(1-s))/p + 1/p + 1/x := by
    rcases lt_or_ge s 0 with h | h
    · have hb : harmonic n s ≤ (p-1)/(1-s) := by
        rw [hbase]
        exact (partialPower_negative_bounds n h).1
      have hh := div_le_div_of_nonneg_right hb hp.le
      rw [hi] at hh
      rw [hstep, add_div, ht]
      have hz : 0 ≤ 1/p := by positivity
      linarith
    · have hb : harmonic (n+1) s ≤ 1 + (p-1)/(1-s) := by
        rw [hsucc]
        exact (partialPower_bounds n h hs).2
      have hh := div_le_div_of_nonneg_right hb hp.le
      rw [add_div, hi] at hh
      have hz : 0 ≤ 1/x := by positivity
      linarith
  have hl := div_le_div_of_nonneg_right hlo hp.le
  rw [hi] at hl
  change |harmonic (n+1) s / p - 1/(1-s)| ≤ _ / p + 1/x
  rw [add_div, abs_le]
  have hz : 0 ≤ (1/(1-s))/p := by positivity
  have hz' : 0 ≤ 1/p := by positivity
  have hz'' : 0 ≤ 1/x := by positivity
  constructor
  · linarith
  · linarith

theorem feasibleHarmonic_scaled_uniform_bound (n : ℕ) {s b : ℝ}
    (hs : s ≤ b) (hb : b < 1) :
    |harmonic (n+1) s / ((n : ℝ)+1) ^ (1-s) - 1/(1-s)| ≤
      (1 + 1/(1-b)) / ((n : ℝ)+1) ^ (1-b) + 1/((n : ℝ)+1) := by
  have hd : 0 < 1-b := by linarith
  have hd' : 0 < 1-s := by linarith
  have hx : 1 ≤ (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr : 1/(1-s) ≤ 1/(1-b) := by
    apply (div_le_div_iff₀ hd' hd).2
    linarith
  have hp : ((n : ℝ)+1) ^ (1-b) ≤ ((n : ℝ)+1) ^ (1-s) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc
    _ ≤ (1 + 1/(1-s)) / ((n : ℝ)+1) ^ (1-s) + 1/((n : ℝ)+1) :=
      feasibleHarmonic_scaled_error n (lt_of_le_of_lt hs hb)
    _ ≤ _ := by
      gcongr

theorem feasibleHarmonic_scaled_uniform {b : ℝ} (hb : b < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℝ, s ≤ b →
      |harmonic (n+1) s / ((n : ℝ)+1) ^ (1-s) - 1/(1-s)| < ε := by
  have hc : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => ((n : ℝ)+1) ^ (1-b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hb)).comp hc
  have h1 : Tendsto (fun n : ℕ => (1+1/(1-b)) / ((n : ℝ)+1) ^ (1-b))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hp
  have h2 : Tendsto (fun n : ℕ => 1/((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc
  have h := h1.add h2
  simp only [add_zero] at h
  rw [Metric.tendsto_atTop] at h
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, ?_⟩
  intro n hn s hs
  have hh := hN n hn
  rw [Real.dist_eq, sub_zero] at hh
  exact lt_of_le_of_lt (feasibleHarmonic_scaled_uniform_bound n hs hb)
    (lt_of_le_of_lt (le_abs_self _) hh)

end
end NRRGProportionalCutoff
