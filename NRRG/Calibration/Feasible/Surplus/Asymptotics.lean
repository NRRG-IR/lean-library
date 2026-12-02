import NRRG.Calibration.Feasible.Surplus.Geometry

/-! Collection I — Phase III.5F.4D.4C.2: surplus asymptotic geometry. -/
open Filter Topology
namespace NRRGProportionalCutoff
noncomputable section

def feasibleSurplusSeparation (d u : ℝ) : ℝ :=
  1/(1-u^2)^2+d/(2*(1+u)^2)

theorem feasibleSurplus_inverse {d u : ℝ} (hu : u < 1)
    (he : feasibleSurplusBalance d u = 0) :
    d = 2*u/(1-u)^2-(1+u)^2 := by
  have hn : (1-u)^2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have h : d + (1+u)^2 = 2*u/(1-u)^2 := by
    apply (eq_div_iff hn).2
    unfold feasibleSurplusBalance at he
    nlinarith only [he]
  linarith only [h]

theorem feasibleSurplusSeparation_eq {d u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (he : feasibleSurplusBalance d u = 0) :
    feasibleSurplusSeparation d u = (1+u)/(1-u^2)^2-1/2 := by
  have ha : 1-u ≠ 0 := by linarith
  have hb : 1+u ≠ 0 := by linarith
  have hc : 1-u^2 ≠ 0 := by nlinarith [mul_pos hu0 (sub_pos.mpr hu1)]
  unfold feasibleSurplusSeparation
  rw [feasibleSurplus_inverse hu1 he]
  field_simp [ha, hb, hc]; ring

theorem feasibleSurplusDeficit_identity {d u : ℝ}
    (he : feasibleSurplusBalance d u = 0) :
    d*(1-u)^2 = 2*u-(1-u^2)^2 := by
  unfold feasibleSurplusBalance at he
  nlinarith only [he]

theorem feasibleSurplusCoordinate_tendsto (u : ℕ → ℝ)
    (hu : ∀ d, 0 < u d ∧ u d < 1 ∧ feasibleSurplusBalance (d : ℝ) (u d) = 0) :
    Tendsto u atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.2
  intro e he
  obtain ⟨N, hN⟩ := exists_nat_gt (2/e^2)
  filter_upwards [eventually_ge_atTop N] with d hd
  have hD : 2/e^2 < (d : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hd)
  have hE : 2 < (d : ℝ)*e^2 := by
    have h := (div_lt_iff₀ (sq_pos_of_ne_zero he.ne')).1 hD
    linarith only [h]
  have hB := feasibleSurplusDeficit_identity (hu d).2.2
  have hbound : (d : ℝ)*(1-u d)^2 ≤ 2 := by
    nlinarith only [hB, (hu d).2.1, sq_nonneg (1-u d^2)]
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hu d).2.1)]
  by_contra hn
  have hh : e ≤ 1-u d := by linarith
  have hs : e^2 ≤ (1-u d)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 1-u d+e by linarith [(hu d).2.1])]
  have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))
  linarith only [hm, hE, hbound]

theorem feasibleSurplusDegree_tendsto (u : ℕ → ℝ)
    (hu : ∀ d, 0 < u d ∧ u d < 1 ∧ feasibleSurplusBalance (d : ℝ) (u d) = 0) :
    Tendsto (fun d : ℕ => u d/(1+u d)) atTop (𝓝 (1/2)) := by
  have h := feasibleSurplusCoordinate_tendsto u hu
  have hden : Tendsto (fun d : ℕ => 1+u d) atTop (𝓝 (1+1 : ℝ)) :=
    tendsto_const_nhds.add h
  have ht := h.div hden (by norm_num : (1+1 : ℝ) ≠ 0)
  convert ht using 1; norm_num

theorem feasibleSurplusDeficit_scaled_tendsto (u : ℕ → ℝ)
    (hu : ∀ d, 0 < u d ∧ u d < 1 ∧ feasibleSurplusBalance (d : ℝ) (u d) = 0) :
    Tendsto (fun d : ℕ => (d : ℝ)*(1-u d)^2) atTop (𝓝 2) := by
  have h := feasibleSurplusCoordinate_tendsto u hu
  have hc : Continuous (fun x : ℝ => 2*x-(1-x^2)^2) := by fun_prop
  have ht := ((hc.continuousAt : ContinuousAt _ (1 : ℝ))).tendsto.comp h
  have heq : (fun d : ℕ => (d : ℝ)*(1-u d)^2) = (fun d : ℕ => 2*u d-(1-u d^2)^2) := by
    funext d
    exact feasibleSurplusDeficit_identity (hu d).2.2
  rw [heq]
  convert ht using 1 <;> norm_num [Function.comp_def]

theorem feasibleSurplusEffectiveRank_scaled_tendsto (u : ℕ → ℝ)
    (hu : ∀ d, 0 < u d ∧ u d < 1 ∧ feasibleSurplusBalance (d : ℝ) (u d) = 0) :
    Tendsto (fun d : ℕ => (d : ℝ)*(1-u d^2)^2) atTop (𝓝 8) := by
  have h := feasibleSurplusCoordinate_tendsto u hu
  have ht := (feasibleSurplusDeficit_scaled_tendsto u hu).mul ((tendsto_const_nhds.add h).pow 2 :
      Tendsto (fun d : ℕ => (1+u d)^2) atTop (𝓝 ((1+1)^2)))
  convert ht using 1
  · funext d
    ring
  · norm_num

theorem feasibleSurplusSeparation_scaledEffective_tendsto (u : ℕ → ℝ)
    (hu : ∀ d, 0 < u d ∧ u d < 1 ∧ feasibleSurplusBalance (d : ℝ) (u d) = 0) :
    Tendsto (fun d : ℕ => feasibleSurplusSeparation (d : ℝ) (u d)*(1-u d^2)^2) atTop (𝓝 2) := by
  have h := feasibleSurplusCoordinate_tendsto u hu
  have hc : Continuous (fun x : ℝ => 1+x-(1-x^2)^2/2) := by fun_prop
  have ht := ((hc.continuousAt : ContinuousAt _ (1 : ℝ))).tendsto.comp h
  have heq : (fun d : ℕ => feasibleSurplusSeparation (d : ℝ) (u d)*(1-u d^2)^2) =
      (fun d : ℕ => 1+u d-(1-u d^2)^2/2) := by
    funext d
    rw [feasibleSurplusSeparation_eq (hu d).1 (hu d).2.1 (hu d).2.2]
    have hn : 1-u d^2 ≠ 0 := by nlinarith [mul_pos (hu d).1 (sub_pos.mpr (hu d).2.1)]
    field_simp [hn]
  rw [heq]
  convert ht using 1 <;> norm_num [Function.comp_def]

theorem feasibleSurplusSeparation_scaled_tendsto (u : ℕ → ℝ)
    (hu : ∀ d, 0 < u d ∧ u d < 1 ∧ feasibleSurplusBalance (d : ℝ) (u d) = 0) :
    Tendsto (fun d : ℕ => feasibleSurplusSeparation (d : ℝ) (u d)/(d : ℝ)) atTop (𝓝 (1/4)) := by
  have ht := (feasibleSurplusSeparation_scaledEffective_tendsto u hu).div
    (feasibleSurplusEffectiveRank_scaled_tendsto u hu) (by norm_num : (8 : ℝ) ≠ 0)
  have heq : (fun d : ℕ => feasibleSurplusSeparation (d : ℝ) (u d)*(1-u d^2)^2 / ((d : ℝ)*(1-u
      d^2)^2)) =
      (fun d : ℕ => feasibleSurplusSeparation (d : ℝ) (u d)/(d : ℝ)) := by
    funext d
    have hn : 1-u d^2 ≠ 0 := by
      nlinarith [mul_pos (hu d).1 (sub_pos.mpr (hu d).2.1)]
    by_cases hd : (d : ℝ) = 0
    · simp [hd]
    · field_simp [hn, hd]
  change Tendsto (fun d : ℕ => feasibleSurplusSeparation (d : ℝ) (u d)*(1-u d^2)^2 / ((d : ℝ)*(1-u
      d^2)^2)) atTop (𝓝 (2/8 : ℝ)) at ht
  rw [heq] at ht
  convert ht using 1; norm_num

end
end NRRGProportionalCutoff
