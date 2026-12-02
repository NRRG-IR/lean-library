import NRRG.Calibration.Feasible.Uniform.MovingWeightLimits

/-! Collection I — Phase III.3B.3: logarithmic boundary asymptotics. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- Two-sided logarithmic bounds, including the zero-deficit endpoint. -/
theorem boundaryLog_bounds {x : ℝ} (hx : x < 1) :
    -x / (1 - x) ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x := by
  have hy : 0 < 1 - x := sub_pos.mpr hx
  have hu := Real.log_le_sub_one_of_pos hy
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at hl
  constructor
  · have he : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      apply (eq_div_iff hy.ne').2
      rw [sub_mul, inv_mul_cancel₀ hy.ne', one_mul]
      ring
    rw [he] at hl
    rw [neg_div]
    linarith only [hl]
  · linarith only [hu]

/-- The moving logarithmic exponent converges without dividing by the deficit. -/
theorem boundaryLogExponent_tendsto
    {x p : ℕ → ℝ} {lam : ℝ}
    (hx : Tendsto x atTop (𝓝 0))
    (hp : ∀ᶠ C in atTop, 0 ≤ p C)
    (hpx : Tendsto (fun C => p C * x C) atTop (𝓝 lam)) :
    Tendsto (fun C => (p C + 1) * Real.log (1 - x C)) atTop (𝓝 (-lam)) := by
  have ht : Tendsto (fun C => (p C + 1) * x C) atTop (𝓝 lam) := by
    have h := hpx.add hx
    rw [add_zero] at h
    apply h.congr'
    filter_upwards with C
    ring
  have hd : Tendsto (fun C => 1 - x C) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hx
  have hl : Tendsto (fun C => -((p C + 1) * x C) / (1 - x C))
      atTop (𝓝 (-lam)) := by
    have h := ht.neg.div hd (by norm_num : (1 : ℝ) ≠ 0)
    rw [div_one] at h
    change Tendsto (fun C => -((p C + 1) * x C) / (1 - x C))
      atTop (𝓝 (-lam)) at h
    exact h
  have hu := ht.neg
  have he : ∀ᶠ C in atTop, x C < 1 := hx.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [he, hp] with C hc hpC
    have hb := (boundaryLog_bounds hc).1
    calc
      -((p C + 1) * x C) / (1 - x C) =
          (p C + 1) * (-x C / (1 - x C)) := by ring
      _ ≤ (p C + 1) * Real.log (1 - x C) :=
        mul_le_mul_of_nonneg_left hb (by linarith)
  · filter_upwards [he, hp] with C hc hpC
    have hb := (boundaryLog_bounds hc).2
    calc
      (p C + 1) * Real.log (1 - x C) ≤ (p C + 1) * (-x C) :=
        mul_le_mul_of_nonneg_left hb (by linarith)
      _ = -((p C + 1) * x C) := by ring

/-- Exponential boundary limit for arbitrary moving nonnegative powers. -/
theorem boundaryRatioPower_tendsto
    {x p : ℕ → ℝ} {lam : ℝ}
    (hx : Tendsto x atTop (𝓝 0))
    (hp : ∀ᶠ C in atTop, 0 ≤ p C)
    (hpx : Tendsto (fun C => p C * x C) atTop (𝓝 lam)) :
    Tendsto (fun C => (1 - x C) ^ (p C + 1)) atTop (𝓝 (Real.exp (-lam))) := by
  have ht := Real.continuous_exp.continuousAt.tendsto.comp
    (boundaryLogExponent_tendsto hx hp hpx)
  apply ht.congr'
  filter_upwards [hx.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with C hc
  change Real.exp ((p C + 1) * Real.log (1 - x C)) = (1 - x C) ^ (p C + 1)
  rw [Real.rpow_def_of_pos (sub_pos.mpr hc), mul_comm]

end
end NRRGProportionalCutoff
