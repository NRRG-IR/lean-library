import NRRG.Calibration.Feasible.Risk.UnconditionalRisk

/-! Collection I — Phase III.5F.4A.1: algebraic limiting equilibrium. -/
namespace NRRGProportionalCutoff
noncomputable section

def feasibleRefinedRatioRisk (u : ℝ) : ℝ := u ^ 2 / (1 - u ^ 2) - u

def feasibleRefinedBalance (u : ℝ) : ℝ := 2 * u - (1 - u ^ 2) ^ 2

theorem feasibleRefinedBalance_exists :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ feasibleRefinedBalance u = 0 := by
  have hc : Continuous feasibleRefinedBalance := by
    unfold feasibleRefinedBalance
    fun_prop
  have h0 : feasibleRefinedBalance 0 = -1 := by norm_num [feasibleRefinedBalance]
  have h1 : feasibleRefinedBalance 1 = 2 := by norm_num [feasibleRefinedBalance]
  have hz : (0 : ℝ) ∈ Set.Icc (feasibleRefinedBalance 0) (feasibleRefinedBalance 1) := by
    rw [h0, h1]
    constructor <;> norm_num
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn hz
  have hu0 : 0 < u := by
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h, h0] at he
      norm_num at he
    · exact h
  have hu1 : u < 1 := by
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h, h1] at he
      norm_num at he
    · exact h
  exact ⟨u, hu0, hu1, he⟩

theorem feasibleRefinedRatioRisk_gap {u v : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : -1 < v) (hv1 : v < 1)
    (he : feasibleRefinedBalance u = 0) :
    feasibleRefinedRatioRisk v - feasibleRefinedRatioRisk u =
      (v-u)^2 * (1 + (v+u)*(1-u^2)) / ((1-v^2)*(1-u^2)) := by
  have ha : 0 < 1-u^2 := by
    nlinarith [mul_pos (show 0 < 1-u by linarith)
      (show 0 < 1+u by linarith)]
  have hb : 0 < 1-v^2 := by
    nlinarith [mul_pos (show 0 < 1-v by linarith)
      (show 0 < 1+v by linarith)]
  unfold feasibleRefinedBalance at he
  unfold feasibleRefinedRatioRisk
  field_simp [ne_of_gt ha, ne_of_gt hb]
  linear_combination (v-u) * he

theorem feasibleRefinedRatioRisk_strict_min {u v : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : -1 < v) (hv1 : v < 1)
    (he : feasibleRefinedBalance u = 0) (hne : v ≠ u) :
    feasibleRefinedRatioRisk u < feasibleRefinedRatioRisk v := by
  have ha : 0 < 1-u^2 := by
    nlinarith [mul_pos (show 0 < 1-u by linarith)
      (show 0 < 1+u by linarith)]
  have hb : 0 < 1-v^2 := by
    nlinarith [mul_pos (show 0 < 1-v by linarith)
      (show 0 < 1+v by linarith)]
  have hc : 0 < 1+(v+u)*(1-u^2) := by
    have h := mul_pos (show 0 < v+u+1 by linarith) ha
    nlinarith [sq_nonneg u]
  have hd : 0 < (v-u)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hg := feasibleRefinedRatioRisk_gap hu0 hu1 hv0 hv1 he
  have hp := div_pos (mul_pos hd hc) (mul_pos hb ha)
  linarith

theorem feasibleRefinedRatioRisk_unique_min :
    ∃! u : ℝ, -1 < u ∧ u < 1 ∧
      ∀ v : ℝ, -1 < v → v < 1 → feasibleRefinedRatioRisk u ≤ feasibleRefinedRatioRisk v := by
  obtain ⟨u, hu0, hu1, he⟩ := feasibleRefinedBalance_exists
  have hu : -1 < u := by linarith
  refine ⟨u, ⟨hu, hu1, ?_⟩, ?_⟩
  · intro v hv0 hv1
    by_cases h : v = u
    · subst v
      exact le_rfl
    · exact (feasibleRefinedRatioRisk_strict_min hu0 hu1 hv0 hv1 he h).le
  · intro v hv
    by_contra h
    exact (not_lt_of_ge (hv.2.2 u hu hu1))
      (feasibleRefinedRatioRisk_strict_min hu0 hu1 hv.1 hv.2.1 he h)

end
end NRRGProportionalCutoff
