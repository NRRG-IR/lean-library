import NRRG.Calibration.Feasible.FixedDeficit.Minimizer

/-! Collection I — Phase III.4E.3A: amplitude bracketing. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- Fixed normalized power is a reference trajectory. -/
theorem fixedDeficitReferenceAmplitude_tendsto {a : ℝ} (ha : 0 < a) (d : ℕ) :
    Tendsto (fun C : ℕ => feasibleFullTotal C (C - d) (-((C : ℝ) * a)))
      atTop (𝓝 (Real.exp (-((d : ℝ) * a)))) := by
  have hr : Tendsto (fun C : ℕ => ((C : ℝ) * a) / (C : ℝ))
      atTop (𝓝 a) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
    have hz : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
    exact ((div_eq_iff hz).2 (mul_comm _ _)).symm
  exact fixedDeficitAmplitude_tendsto ha hr d

/-- A lower bound on normalized power gives an upper amplitude bound. -/
theorem fixedDeficitAmplitude_upper_bracket {d : ℕ} (hd : 1 ≤ d)
    {s : ℕ → ℝ} {a : ℝ} {C : ℕ} (hC : d < C)
    (ha : a ≤ -s C / (C : ℝ)) :
    feasibleFullTotal C (C - d) (s C) ≤
      feasibleFullTotal C (C - d) (-((C : ℝ) * a)) := by
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have h := (le_div_iff₀ hc).mp ha
  apply (feasibleFullTotal_strictMono (by omega : 0 < C - d)
    (by omega : C - d < C)).monotone
  linarith only [h, mul_comm a (C : ℝ)]

/-- An upper bound on normalized power gives a lower amplitude bound. -/
theorem fixedDeficitAmplitude_lower_bracket {d : ℕ} (hd : 1 ≤ d)
    {s : ℕ → ℝ} {a : ℝ} {C : ℕ} (hC : d < C)
    (ha : -s C / (C : ℝ) ≤ a) :
    feasibleFullTotal C (C - d) (-((C : ℝ) * a)) ≤
      feasibleFullTotal C (C - d) (s C) := by
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have h := (div_le_iff₀ hc).mp ha
  apply (feasibleFullTotal_strictMono (by omega : 0 < C - d)
    (by omega : C - d < C)).monotone
  linarith only [h, mul_comm a (C : ℝ)]

/-- Small normalized powers force amplitude above any threshold below one. -/
theorem fixedDeficitAmplitude_eventually_gt_of_small_power {d : ℕ} (hd : 1 ≤ d)
    {s : ℕ → ℝ} {b : ℝ} (hb : b < 1)
    (hs : ∀ a : ℝ, 0 < a → ∀ᶠ C in atTop, -s C / (C : ℝ) ≤ a) :
    ∀ᶠ C in atTop, b < feasibleFullTotal C (C - d) (s C) := by
  let q : ℝ := (max b 0 + 1) / 2
  have hq0 : 0 < q := by dsimp [q]; have := le_max_right b (0 : ℝ); linarith
  have hq1 : q < 1 := by
    dsimp [q]
    have h := max_lt hb (by norm_num : (0 : ℝ) < 1)
    linarith
  have hbq : b < q := by
    dsimp [q]
    have h := le_max_left b (0 : ℝ)
    linarith
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let a := -Real.log q / (d : ℝ)
  have ha : 0 < a := div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) hd0
  have he : Real.exp (-((d : ℝ) * a)) = q := by
    have h : -((d : ℝ) * a) = Real.log q := by
      dsimp [a]
      rw [mul_comm (d : ℝ), div_mul_cancel₀ _ hd0.ne', neg_neg]
    rw [h, Real.exp_log hq0]
  have href := fixedDeficitReferenceAmplitude_tendsto ha d
  rw [he] at href
  filter_upwards [href.eventually (lt_mem_nhds hbq), hs a ha,
    eventually_ge_atTop (d + 1)] with C h₁ h₂ h₃
  exact h₁.trans_le (fixedDeficitAmplitude_lower_bracket hd (by omega) h₂)

/-- Large normalized powers force amplitude below any positive threshold. -/
theorem fixedDeficitAmplitude_eventually_lt_of_large_power {d : ℕ} (hd : 1 ≤ d)
    {s : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hs : ∀ a : ℝ, 0 < a → ∀ᶠ C in atTop, a ≤ -s C / (C : ℝ)) :
    ∀ᶠ C in atTop, feasibleFullTotal C (C - d) (s C) < b := by
  let q : ℝ := min b 1 / 2
  have hq0 : 0 < q := div_pos (lt_min hb (by norm_num)) (by norm_num)
  have hq1 : q < 1 := by
    dsimp [q]
    have h := min_le_right b (1 : ℝ)
    linarith
  have hqb : q < b := by
    dsimp [q]
    have h := min_le_left b (1 : ℝ)
    linarith
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let a := -Real.log q / (d : ℝ)
  have ha : 0 < a := div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) hd0
  have he : Real.exp (-((d : ℝ) * a)) = q := by
    have h : -((d : ℝ) * a) = Real.log q := by
      dsimp [a]
      rw [mul_comm (d : ℝ), div_mul_cancel₀ _ hd0.ne', neg_neg]
    rw [h, Real.exp_log hq0]
  have href := fixedDeficitReferenceAmplitude_tendsto ha d
  rw [he] at href
  filter_upwards [href.eventually (gt_mem_nhds hqb), hs a ha,
    eventually_ge_atTop (d + 1)] with C h₁ h₂ h₃
  exact (fixedDeficitAmplitude_upper_bracket hd (by omega) h₂).trans_lt h₁

end
end NRRGProportionalCutoff
