import NRRG.Calibration.Feasible.Surplus.UniformActualRisk

/-! Collection I — Phase III.5F.4D.4A: surplus equilibrium. -/
namespace NRRGProportionalCutoff
noncomputable section

def feasibleSurplusRatioRisk (d u : ℝ) : ℝ :=
  feasibleRefinedRatioRisk u - d*u/(1+u)

def feasibleSurplusBalance (d u : ℝ) : ℝ :=
  2*u - (1-u)^2*((1+u)^2+d)

theorem feasibleSurplusBalance_exists {d : ℝ} (hd : 0 ≤ d) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ feasibleSurplusBalance d u = 0 := by
  have hc : Continuous (feasibleSurplusBalance d) := by
    unfold feasibleSurplusBalance
    fun_prop
  have h0 : feasibleSurplusBalance d 0 = -(1+d) := by
    norm_num [feasibleSurplusBalance]
  have h1 : feasibleSurplusBalance d 1 = 2 := by
    norm_num [feasibleSurplusBalance]
  have hz : (0 : ℝ) ∈ Set.Icc (feasibleSurplusBalance d 0) (feasibleSurplusBalance d 1) := by
    rw [h0, h1]
    constructor <;> linarith
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn hz
  have hu0 : 0 < u := by
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h, h0] at he
      linarith
    · exact h
  have hu1 : u < 1 := by
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h, h1] at he
      norm_num at he
    · exact h
  exact ⟨u, hu0, hu1, he⟩

theorem feasibleSurplusRatioRisk_gap {d u v : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : -1 < v) (hv1 : v < 1)
    (he : feasibleSurplusBalance d u = 0) :
    feasibleSurplusRatioRisk d v - feasibleSurplusRatioRisk d u =
      (v-u)^2 * ((1+u^2+2*u*v)/((1-v^2)*(1-u^2)^2) +
        d/((1+v)*(1+u)^2)) := by
  have ha : 0 < 1-u^2 := by nlinarith [mul_pos hu0 (sub_pos.mpr hu1)]
  have hb : 0 < 1-v^2 := by
    nlinarith [mul_pos (show 0 < 1-v by linarith) (show 0 < 1+v by linarith)]
  have hp : 0 < 1+u := by linarith
  have hq : 0 < 1+v := by linarith
  have hs : 2*u/(1-u^2)^2 = 1+d/(1+u)^2 := by
    unfold feasibleSurplusBalance at he
    field_simp [ha.ne', hp.ne']
    linear_combination (1+u)^2 * he
  have hbase : v^2/(1-v^2) - u^2/(1-u^2) - (2*u/(1-u^2)^2)*(v-u) =
      (v-u)^2*(1+u^2+2*u*v)/((1-v^2)*(1-u^2)^2) := by
    field_simp [ha.ne', hb.ne']; ring
  have htilt : -d*v/(1+v) + d*u/(1+u) + (d/(1+u)^2)*(v-u) =
      (v-u)^2*d/((1+v)*(1+u)^2) := by
    field_simp [hp.ne', hq.ne']; ring
  unfold feasibleSurplusRatioRisk feasibleRefinedRatioRisk
  rw [show (v-u)^2 * ((1+u^2+2*u*v)/((1-v^2)*(1-u^2)^2) + d/((1+v)*(1+u)^2)) =
    (v-u)^2*(1+u^2+2*u*v)/((1-v^2)*(1-u^2)^2) + (v-u)^2*d/((1+v)*(1+u)^2) by ring]
  rw [← hbase, ← htilt, hs]
  ring

theorem feasibleSurplusRatioRisk_quadratic {d u v : ℝ}
    (hd : 0 ≤ d) (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : -1 < v) (hv1 : v < 1) (he : feasibleSurplusBalance d u = 0) :
    (v-u)^2 ≤ feasibleSurplusRatioRisk d v - feasibleSurplusRatioRisk d u := by
  have ha : 0 < 1-u^2 := by nlinarith [mul_pos hu0 (sub_pos.mpr hu1)]
  have hb : 0 < 1-v^2 := by
    nlinarith [mul_pos (show 0 < 1-v by linarith) (show 0 < 1+v by linarith)]
  have hden : 0 < (1-v^2)*(1-u^2)^2 := mul_pos hb (pow_pos ha 2)
  have hn : (1-v^2)*(1-u^2)^2 ≤ 1+u^2+2*u*v := by
    nlinarith only [sq_nonneg (u+v), mul_nonneg (mul_nonneg (sq_nonneg u)
      (show 0 ≤ 2-u^2 by linarith)) hb.le]
  have hbase : 1 ≤ (1+u^2+2*u*v)/((1-v^2)*(1-u^2)^2) := by
    apply (le_div_iff₀ hden).2
    simpa only [one_mul] using hn
  have ht : 0 ≤ d/((1+v)*(1+u)^2) :=
    div_nonneg hd (mul_nonneg (by linarith) (sq_nonneg _))
  rw [feasibleSurplusRatioRisk_gap hu0 hu1 hv0 hv1 he]
  have hsum : 1 ≤ (1+u^2+2*u*v)/((1-v^2)*(1-u^2)^2) +
      d/((1+v)*(1+u)^2) := by linarith
  have h := mul_le_mul_of_nonneg_left hsum (sq_nonneg (v-u))
  simpa only [mul_one] using h

theorem feasibleSurplusRatioRisk_unique_min {d : ℝ} (hd : 0 ≤ d) :
    ∃! u : ℝ, -1 < u ∧ u < 1 ∧
      ∀ v : ℝ, -1 < v → v < 1 → feasibleSurplusRatioRisk d u ≤ feasibleSurplusRatioRisk d v := by
  obtain ⟨u, hu0, hu1, he⟩ := feasibleSurplusBalance_exists hd
  have hu : -1 < u := by linarith
  refine ⟨u, ⟨hu, hu1, ?_⟩, ?_⟩
  · intro v hv0 hv1
    have h := feasibleSurplusRatioRisk_quadratic hd hu0 hu1 hv0 hv1 he
    linarith [sq_nonneg (v-u)]
  · intro v hv
    have h := feasibleSurplusRatioRisk_quadratic hd hu0 hu1 hv.1 hv.2.1 he
    have hh := hv.2.2 u hu hu1
    by_contra hn
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    linarith

end
end NRRGProportionalCutoff
