import NRRG.Calibration.Feasible.Surplus.Degree

/-! Collection I — Phase III.5F.4D.4C.1: surplus geometry. -/
namespace NRRGProportionalCutoff
noncomputable section

theorem feasibleSurplusBalance_strictMonoOn {d x y : ℝ}
    (hd : 0 ≤ d) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    feasibleSurplusBalance d x < feasibleSurplusBalance d y := by
  have hx1 : x ≤ 1 := by linarith
  have hy0 : 0 ≤ y := by linarith
  have h1 : 0 ≤ (1-x^2)^2-(1-y^2)^2 := by
    have h : 0 ≤ y^2-x^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le)
        (show 0 ≤ y+x by linarith)]
    have h' : 0 ≤ 2-x^2-y^2 := by
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1), mul_nonneg hy0 (sub_nonneg.mpr hy)]
    nlinarith only [mul_nonneg h h']
  have h2 : 0 ≤ (1-x)^2-(1-y)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy.le) (show 0 ≤ 2-x-y by linarith)]
  unfold feasibleSurplusBalance
  nlinarith only [h1, mul_nonneg hd h2, hxy]

theorem feasibleSurplusEquilibrium_strictMono {d e u v : ℝ}
    (hd : 0 ≤ d) (hde : d < e)
    (_hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hu : feasibleSurplusBalance d u = 0) (hv : feasibleSurplusBalance e v = 0) : u < v := by
  have hp : 0 < (e-d)*(1-v)^2 := mul_pos (sub_pos.mpr hde) (sq_pos_of_ne_zero (by linarith))
  have hb : 0 < feasibleSurplusBalance d v := by
    unfold feasibleSurplusBalance at hv ⊢
    nlinarith only [hp, hv]
  by_contra hn
  have hle : v ≤ u := le_of_not_gt hn
  rcases eq_or_lt_of_le hle with h | h
  · rw [h, hu] at hb
    exact (lt_irrefl 0) hb
  · have hh := feasibleSurplusBalance_strictMonoOn hd hv0.le h hu1.le
    rw [hu] at hh
    exact (not_lt_of_ge hb.le) hh

theorem feasibleSurplusDegree_strictMono {d e : ℕ} {s t : ℝ}
    (hde : d < e) (hs0 : 0 < s) (hs : s < 1 / 2) (ht0 : 0 < t) (ht : t < 1 / 2)
    (he : 2 * s * (1 - s) ^ 3 = (1 - 2 * s) ^ 2 * (1 + (d : ℝ) * (1 - s) ^ 2))
    (hf : 2 * t * (1 - t) ^ 3 = (1 - 2 * t) ^ 2 * (1 + (e : ℝ) * (1 - t) ^ 2)) : s < t := by
  have h := feasibleSurplusEquilibrium_strictMono (Nat.cast_nonneg d)
    (show (d : ℝ) < (e : ℝ) by exact_mod_cast hde)
    (show 0 < feasibleRefinedCoordinate s from div_pos hs0 (by linarith))
    (feasibleRefinedCoordinate_mem hs).2
    (show 0 < feasibleRefinedCoordinate t from div_pos ht0 (by linarith))
    (feasibleRefinedCoordinate_mem ht).2
    ((feasibleSurplusBalance_degree (d : ℝ) hs).2 he)
    ((feasibleSurplusBalance_degree (e : ℝ) ht).2 hf)
  unfold feasibleRefinedCoordinate at h
  have hh := (div_lt_div_iff₀ (show 0 < 1-s by linarith) (show 0 < 1-t by linarith)).1 h
  nlinarith only [hh]

theorem feasibleSurplusEffectiveRank_strictAnti {u v : ℝ}
    (hu : 0 < u) (huv : u < v) : 1-v^2 < 1-u^2 := by
  nlinarith only [mul_pos (sub_pos.mpr huv) (show 0 < v+u by linarith)]

theorem feasibleSurplusBalance_zero (u : ℝ) :
    feasibleSurplusBalance 0 u = feasibleRefinedBalance u := by
  unfold feasibleSurplusBalance feasibleRefinedBalance
  ring

theorem feasibleSurplusRatioRisk_quadratic_effective {d u v : ℝ}
    (hd : 0 ≤ d) (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : -1 < v) (hv1 : v < 1) (he : feasibleSurplusBalance d u = 0) :
    (1/(1-u^2)^2+d/(2*(1+u)^2))*(v-u)^2 ≤
      feasibleSurplusRatioRisk d v-feasibleSurplusRatioRisk d u := by
  have ha : 0 < 1-u^2 := by nlinarith [mul_pos hu0 (sub_pos.mpr hu1)]
  have hb : 0 < 1-v^2 := by
    nlinarith [mul_pos (show 0 < 1-v by linarith) (show 0 < 1+v by linarith)]
  have hbase : 1/(1-u^2)^2 ≤ (1+u^2+2*u*v)/((1-v^2)*(1-u^2)^2) := by
    apply (div_le_div_iff₀ (pow_pos ha 2) (mul_pos hb (pow_pos ha 2))).2
    have hn : 1-v^2 ≤ 1+u^2+2*u*v := by nlinarith only [sq_nonneg (u+v)]
    simpa only [one_mul, mul_comm] using mul_le_mul_of_nonneg_right hn (sq_nonneg (1-u^2))
  have hp : 0 < (1+u)^2 := pow_pos (by linarith) 2
  have htilt : d/(2*(1+u)^2) ≤ d/((1+v)*(1+u)^2) := by
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hp) (mul_pos (by linarith) hp)).2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hp.le) hd
  rw [feasibleSurplusRatioRisk_gap hu0 hu1 hv0 hv1 he]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_right (add_le_add hbase htilt) (sq_nonneg (v-u))

end
end NRRGProportionalCutoff
