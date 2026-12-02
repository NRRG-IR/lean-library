import NRRG.Calibration.Feasible.Harmonic.EulerAsymptotics

/-! Collection I — Phase III.5F.3C.2C: negative-degree harmonic extension. -/
namespace NRRGProportionalCutoff
open Filter
open scoped BigOperators Topology
noncomputable section

theorem partialPower_negative_bounds (n : ℕ) {s : ℝ} (hs : s < 0) :
    partialPower n s ≤ (((n : ℝ) + 1) ^ (1 - s) - 1) / (1 - s) ∧
      (((n : ℝ) + 1) ^ (1 - s) - 1) / (1 - s) ≤ partialPower (n + 1) s := by
  have hm : MonotoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc 1 (1 + (n : ℝ))) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow (by linarith [hx.1]) hxy (by linarith)
  have hi : (∫ x in (1 : ℝ)..1 + (n : ℝ), x ^ (-s)) =
      (((n : ℝ) + 1) ^ (1 - s) - 1) / (1 - s) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < -s)), Real.one_rpow]
    simp only [sub_eq_add_neg, add_comm]
  constructor
  · rw [← hi]
    simpa [partialPower, add_comm] using MonotoneOn.sum_le_integral hm
  · rw [← hi]
    unfold partialPower
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_add, Real.one_rpow]
    have h : (∫ x in (1 : ℝ)..1 + (n : ℝ), x ^ (-s)) ≤
        ∑ i ∈ Finset.range n, ((↑(i + 1) : ℝ) + 1) ^ (-s) := by
      simpa [Nat.cast_add, Nat.cast_one, add_comm, add_left_comm] using
        MonotoneOn.integral_le_sum hm
    linarith

theorem feasibleHarmonic_scaled_succ_negative {s : ℝ} (hs : s < 0) :
    Tendsto (fun n : ℕ => harmonic (n + 1) s / ((n : ℝ) + 1) ^ (1 - s))
      atTop (𝓝 (1 / (1 - s))) := by
  have hs1 : 0 < 1 - s := by linarith
  have hc : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 - s)) atTop atTop :=
    (tendsto_rpow_atTop hs1).comp hc
  have he : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ (1 - s))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hp
  have hl : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1) ^ (1 - s)) / (1 - s))
      atTop (𝓝 (1 / (1 - s))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub he).div_const (1 - s)
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc
  have hu := hl.add hinv
  simp only [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards with n
    have hpos : 0 < ((n : ℝ) + 1) ^ (1 - s) := Real.rpow_pos_of_pos (by positivity) _
    rw [harmonic_eq_powerSum]
    change _ ≤ partialPower (n + 1) s / _
    have h := div_le_div_of_nonneg_right (partialPower_negative_bounds n hs).2 hpos.le
    convert h using 1
    field_simp [hpos.ne', hs1.ne']
  · filter_upwards with n
    have hpos : 0 < ((n : ℝ) + 1) ^ (1 - s) := Real.rpow_pos_of_pos (by positivity) _
    have hb : harmonic n s ≤ (((n : ℝ) + 1) ^ (1 - s) - 1) / (1 - s) := by
      rw [harmonic_eq_powerSum]
      exact (partialPower_negative_bounds n hs).1
    rw [feasibleEuler_harmonic_succ, add_div]
    have ht : ((n : ℝ) + 1) ^ (-s) / ((n : ℝ) + 1) ^ (1 - s) = 1 / ((n : ℝ) + 1) := by
      have hx : 0 < (n : ℝ) + 1 := by positivity
      rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
      rw [show -s + -(1 - s) = (-1 : ℝ) by ring, Real.rpow_neg_one, one_div]
    rw [ht]
    apply add_le_add_left
    have h := div_le_div_of_nonneg_right hb hpos.le
    convert h using 1
    field_simp [hpos.ne', hs1.ne']

theorem feasibleHarmonic_scaled_succ {s : ℝ} (hs : s < 1) :
    Tendsto (fun n : ℕ => harmonic (n + 1) s / ((n : ℝ) + 1) ^ (1 - s))
      atTop (𝓝 (1 / (1 - s))) := by
  rcases lt_or_ge s 0 with h | h
  · exact feasibleHarmonic_scaled_succ_negative h
  · exact feasibleHarmonic_scaled_succ_nonneg h hs

theorem feasibleEulerProduct_ratio {a b : ℝ} (ha : a < 1) (hab : a + b < 2) :
    Tendsto (fun C : ℕ => feasibleEulerProduct C a b / harmonic C (a + b - 1))
      atTop (𝓝 (1 / (1 - a))) :=
  feasibleEulerProduct_ratio_of_scaled a b hab (feasibleHarmonic_scaled_succ ha)

theorem feasibleHarmonicCompensation_tendsto {s : ℝ} (hs : s < 1) :
    Tendsto (fun C : ℕ => feasibleEulerProduct C s 1 / harmonic C s)
      atTop (𝓝 (1 / (1 - s))) := by
  simpa only [add_sub_cancel_right] using
    (feasibleEulerProduct_ratio (b := 1) hs (by linarith))

end
end NRRGProportionalCutoff
