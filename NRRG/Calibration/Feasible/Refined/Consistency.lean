import NRRG.Calibration.Feasible.Boundary.CompactContainment

/-! Collection I — Phase III.5F.4C: global refined degree consistency. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

theorem feasibleRefinedDegree_quadratic {u v : ℝ}
    (hu : 0 < u) (hu' : u < 1 / 2) (hv : v < 1 / 2)
    (he : 2 * u * (1 - u) ^ 3 = (1 - 2 * u) ^ 2) :
    (feasibleRefinedCoordinate v - feasibleRefinedCoordinate u)^2 ≤
      feasibleRefinedRisk v - feasibleRefinedRisk u := by
  have huc : 0 < feasibleRefinedCoordinate u := div_pos hu (by linarith)
  have hum := feasibleRefinedCoordinate_mem hu'
  have hvm := feasibleRefinedCoordinate_mem hv
  have hb := (feasibleRefinedBalance_degree hu').2 he
  rw [feasibleRefinedRisk_coordinate hv, feasibleRefinedRisk_coordinate hu']
  exact feasibleRefinedRatioRisk_quadratic huc hum.2 hvm.1 hvm.2 hb

theorem feasibleRefinedApproximateMin_degree {u : ℝ}
    (hu : 0 < u) (hu' : u < 1 / 2)
    (he : 2 * u * (1 - u) ^ 3 = (1 - 2 * u) ^ 2)
    (s : ℕ → ℝ)
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ C : ℕ in atTop, ∀ t : ℝ,
      feasibleCenteredAntagonistRisk C (s C) ≤ feasibleCenteredAntagonistRisk C t + e) :
    Tendsto s atTop (𝓝 u) := by
  have hc : ∀ᶠ C : ℕ in atTop, -8 < s C ∧ s C < 12/25 := by
    apply feasibleRefinedRisk_moving_containment
    filter_upwards [h (1/4) (by norm_num), eventually_ge_atTop (1 : ℕ)] with C hC hpos
    have hz := hC 0
    rw [feasibleCenteredAntagonistRisk_zero C (by omega)] at hz
    linarith
  let b : ℝ := max u (12/25)
  have hb : b < 1/2 := max_lt hu' (by norm_num)
  apply Metric.tendsto_nhds.2
  intro e he'
  let d : ℝ := (e/9)^2/4
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N,hN⟩ := feasibleCenteredAntagonistRisk_uniform (a := -8) hb d hd
  filter_upwards [hc, h d hd, eventually_ge_atTop N] with C hC hcmp hcap
  have hs := hN C hcap (s C) hC.1.le (le_trans hC.2.le (le_max_right _ _))
  have ht := hN C hcap u (by linarith) (le_max_left _ _)
  have hgap := feasibleRefinedDegree_quadratic hu hu' (show s C < 1/2 by linarith [hC.2]) he
  have hsq : (feasibleRefinedCoordinate (s C) - feasibleRefinedCoordinate u)^2 < 3*d := by
    have hs' := (abs_lt.mp hs).1
    have ht' := (abs_lt.mp ht).2
    linarith [hcmp u]
  have hab : |feasibleRefinedCoordinate (s C) - feasibleRefinedCoordinate u| < e/9 := by
    by_contra hn
    have hh := le_of_not_gt hn
    have hp := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ |feasibleRefinedCoordinate (s C) -
        feasibleRefinedCoordinate u| + e/9 by positivity)
    rw [show (|feasibleRefinedCoordinate (s C) - feasibleRefinedCoordinate u| - e/9) *
        (|feasibleRefinedCoordinate (s C) - feasibleRefinedCoordinate u| + e/9) =
        |feasibleRefinedCoordinate (s C) - feasibleRefinedCoordinate u|^2 - (e/9)^2 by ring,
        sq_abs] at hp
    dsimp [d] at hsq
    nlinarith [mul_pos he' he']
  have hp : 0 < 1-s C := by linarith [hC.2]
  have hpu : 0 < 1-u := by linarith
  have hid : s C-u = (feasibleRefinedCoordinate (s C) -
      feasibleRefinedCoordinate u)*((1-s C)*(1-u)) := by
    unfold feasibleRefinedCoordinate
    field_simp [hp.ne', hpu.ne']
    ring
  have hbound : (1-s C)*(1-u) ≤ 9 := by
    calc
      _ ≤ (1-s C)*1 := mul_le_mul_of_nonneg_left (by linarith) hp.le
      _ ≤ 9 := by linarith [hC.1]
  rw [Real.dist_eq, hid, abs_mul, abs_of_pos (mul_pos hp hpu)]
  calc
    _ ≤ |feasibleRefinedCoordinate (s C) - feasibleRefinedCoordinate u| * 9 :=
        mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ < e := by linarith

theorem feasibleFullMSE_refinedApproximateMin_degree {u : ℝ}
    (hu : 0 < u) (hu' : u < 1 / 2)
    (he : 2 * u * (1 - u) ^ 3 = (1 - 2 * u) ^ 2)
    (s : ℕ → ℝ)
    (h : Tendsto (fun C : ℕ => (C : ℝ) *
      (feasibleFullMSE C C (s C) - feasibleOptimalRisk C C)) atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 u) := by
  apply feasibleRefinedApproximateMin_degree hu hu' he s
  intro e he'
  have hh := Metric.tendsto_nhds.1 h (e/6) (by positivity)
  filter_upwards [hh, eventually_ge_atTop (3 : ℕ)] with C hC hc
  intro t
  have hb : BddBelow (Set.range (feasibleFullMSE C C)) :=
    ⟨0, fun x ⟨v,hv⟩ => by rw [← hv]; exact feasibleFullMSE_nonneg_global C C v⟩
  have hi : feasibleOptimalRisk C C ≤ feasibleFullMSE C C t := csInf_le hb ⟨t,rfl⟩
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_left hi (feasibleFullMSE C C (s C))) (show 0 ≤
      (C : ℝ) by positivity)
  rw [Real.dist_eq, sub_zero] at hC
  have ha := le_abs_self ((C : ℝ)*(feasibleFullMSE C C (s C)-feasibleOptimalRisk C C))
  have hx := feasibleFullMSE_equalCapacity_scaled_difference_unconditional C hc (s C) t
  have hx' : 6 * ((C : ℝ)*(feasibleFullMSE C C (s C)-feasibleFullMSE C C t)) =
      feasibleCenteredAntagonistRisk C (s C)-feasibleCenteredAntagonistRisk C t := by
    rw [← hx, mul_assoc]
  linarith

end
end NRRGProportionalCutoff
