import NRRG.Calibration.Feasible.FixedSurplus.Weights

/-! Collection I — Phase III.5D.2: supercapacity boundary risk. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- Moving-degree proxy risk at the supercapacity boundary. -/
theorem feasibleFullProxyMSE_supercapacity_boundary_limit
    {K : ℕ → ℕ} {s : ℕ → ℝ} {a v : ℝ}
    (hK : Tendsto K atTop atTop)
    (hCK : ∀ᶠ C in atTop, C ≤ K C)
    (hb : Tendsto (fun C : ℕ => (C : ℝ) / (K C : ℝ)) atTop (𝓝 1))
    (ha : Tendsto (fun C => feasibleFullTotal C (K C) (s C)) atTop (𝓝 a))
    (hv : Tendsto (fun C => feasibleFullCorrection C (K C) (s C)) atTop (𝓝 v)) :
    Tendsto (fun C => feasibleFullProxyMSE C (K C) (s C)) atTop
      (𝓝 (1 / 80 + (a - 3 / 4)^2 / 3 + v / 6)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hitMoment_limits
  have hBias := (((ha.pow 2).mul h2).sub ((ha.const_mul 2).mul h3)).add h4
  have h := ((hb.pow 2).mul hBias).add
    (((hb.mul h1).sub ((hb.pow 2).mul h2)).mul hv)
  have he : (1 : ℝ)^2 * (a^2 * (1 / 3) - 2 * a * (1 / 4) + 1 / 5) +
      (1 * (1 / 2) - 1^2 * (1 / 3)) * v =
      1 / 80 + (a - 3 / 4)^2 / 3 + v / 6 := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hK.eventually (eventually_ge_atTop (2 : ℕ)), hCK] with C hc hk hck
  exact (feasibleFullProxyMSE_supercapacity_closed (by omega) (by omega) hck (s C)).symm

/-- Limiting risk for a fixed nonnegative surplus. -/
def feasibleFixedSurplusRisk (d : ℕ) (tau : ℝ) : ℝ :=
  1 / 80 + (Real.exp ((d : ℝ) * tau) - 3 / 4)^2 / 3 +
    (Real.exp ((d : ℝ) * (2 * tau)) *
      ((1 - Real.exp (-tau)) / (1 + Real.exp (-tau)))) / 6

/-- Positive normalized power strictly separates the risk from the capacity floor. -/
theorem fixedSurplusRisk_gt_floor (d : ℕ) {tau : ℝ} (htau : 0 < tau) :
    1 / 30 < feasibleFixedSurplusRisk d tau := by
  have hq := fixedDeficitGeometricRatio_bounds htau
  have ha : 1 ≤ Real.exp ((d : ℝ) * tau) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg (Nat.cast_nonneg d) htau.le)
  have hv : 0 < Real.exp ((d : ℝ) * (2 * tau)) *
      ((1 - Real.exp (-tau)) / (1 + Real.exp (-tau))) :=
    mul_pos (Real.exp_pos _) (div_pos (by linarith [hq.2]) (by linarith [hq.1]))
  unfold feasibleFixedSurplusRisk
  nlinarith [sq_nonneg (Real.exp ((d : ℝ) * tau) - 1)]

/-- Actual fixed-surplus risk converges for arbitrary linearly moving negative degree. -/
theorem feasibleFixedSurplusRisk_tendsto {p : ℕ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau))
    (d : ℕ) :
    Tendsto (fun C => feasibleFullMSE C (C + d) (-p C)) atTop
      (𝓝 (feasibleFixedSurplusRisk d tau)) := by
  have hK := fixedSurplusShift_tendsto d
  have hratio := fixedSurplusCutoffRatio_tendsto d
  have hb : Tendsto (fun C : ℕ => (C : ℝ) / ((C + d : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h := hratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    rw [inv_one] at h
    apply h.congr'
    exact Eventually.of_forall fun C => inv_div _ _
  have ha := fixedSurplusAmplitude_tendsto htau hr d
  have hv := feasibleFullCorrection_limit hK ha (fixedSurplusSquareMass_tendsto htau hr d)
  have hp := feasibleFullProxyMSE_supercapacity_boundary_limit hK
    (Eventually.of_forall fun C => (by omega : C ≤ C + d)) hb ha hv
  exact feasibleFullMSE_tendsto_of_proxy_unified hK hratio
    (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 30) (fixedSurplusRisk_gt_floor d htau).le) hp

end
end NRRGProportionalCutoff
