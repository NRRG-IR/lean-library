import NRRG.Calibration.Feasible.Surplus.ReductionMeasures

/-! Collection I — IV.11C.2B: unconditional AP variance and refined measures. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

private theorem surplus_zero_scalar_identity
    (c h a q p₁ p₂ p₃ g b j z : ℝ)
    (hc : c ≠ 0) (hh : h ≠ 0) :
    p₂ * (a / h)^2 + (p₁ - p₂) * ((c * (q / h^2)) / c) -
      2 * (g / c * (a / h) + ((p₂ - p₃) * (b / h)) / c +
        (j * (z / h)) / c) =
    p₂ * (a / h)^2 + (p₁ - p₂) * (q / h^2) -
      2 * ((g*a + (p₂-p₃)*b + j*z) / (c*h)) := by
  field_simp [hc, hh]

set_option maxHeartbeats 2000000 in
-- Retain the existing budget for the multi-component risk limit proof.
theorem feasibleDegreeRisk_surplus_zero_limit (d : ℕ) :
    Tendsto (fun C : ℕ => feasibleDegreeRisk C (C+d) 0)
      atTop (𝓝 (-(1/6 : ℝ))) := by
  have ha : Tendsto (fun C : ℕ => harmonic (C+d) 0 / harmonic C 0)
      atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro e he
    obtain ⟨N,hN⟩ := feasibleSurplusAmplitude_uniform d (a := 0) (b := 0)
      le_rfl (by norm_num) e he
    filter_upwards [eventually_ge_atTop N] with C hC
    rw [Real.dist_eq]
    exact hN C hC 0 le_rfl le_rfl
  have hq : Tendsto (fun C : ℕ => (C : ℝ) *
      (harmonic (C+d) (2*0) / harmonic C 0 ^ 2)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro e he
    obtain ⟨N,hN⟩ := feasibleSurplusConcentration_uniform d (a := 0) (b := 0)
      le_rfl (by norm_num) e he
    filter_upwards [eventually_ge_atTop N] with C hC
    rw [Real.dist_eq]
    simpa using hN C hC 0 le_rfl le_rfl
  have hb : Tendsto (fun C : ℕ => feasibleEulerProduct (C+d) 0 1 / harmonic C 0)
      atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro e he
    obtain ⟨N,hN⟩ := feasibleSurplusCompensation_uniform d (a := 0) (b := 0)
      le_rfl (by norm_num) e he
    filter_upwards [eventually_ge_atTop N] with C hC
    rw [Real.dist_eq]
    simpa using hN C hC 0 le_rfl le_rfl
  have hj : Tendsto (fun C : ℕ => feasibleReflectedAPReciprocal C (C+d) *
      (harmonic (C+d) (0+1) / harmonic C 0)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro e he
    obtain ⟨N,hN⟩ := feasibleSurplusReciprocalResidual_uniform d (a := 0) (b := 0)
      le_rfl (by norm_num) e he
    filter_upwards [eventually_ge_atTop N] with C hC
    rw [Real.dist_eq, sub_zero]
    exact hN C hC 0 le_rfl le_rfl
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hq' := hq.div_atTop hn
  have hb' := (((feasibleSurplusInclusion_two d).sub
    (feasibleSurplusInclusion_three d)).mul hb).div_atTop hn
  have hj' := hj.div_atTop hn
  have h := ((feasibleSurplusInclusion_two d).mul (ha.pow 2)).add
    (((feasibleSurplusInclusion_one d).sub (feasibleSurplusInclusion_two d)).mul hq')
  have hh := h.sub (((((feasibleSurplusReflectedConstant_tendsto d).mul ha).add hb').add
      hj').const_mul (2 : ℝ))
  have hlim : (1/3 : ℝ) * 1^2 + (1/2 - 1/3)*0 - 2*(1/4*1+0+0) = -(1/6 : ℝ) := by norm_num
  rw [hlim] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  have hc : (C : ℝ) ≠ 0 := by positivity
  have hhC : harmonic C 0 ≠ 0 := by
    rw [harmonic_eq_powerSum]
    exact (powerSum_pos (by omega : 0 < C) 0).ne'
  rw [feasibleDegreeRisk_reflected_general]
  unfold feasibleAPHarmonicCoefficient
  simp only [mul_zero, zero_add]
  exact surplus_zero_scalar_identity (C : ℝ) (harmonic C 0)
    (harmonic (C+d) 0) (harmonic (C+d) 0)
    (feasibleInclusion C (C+d) 1) (feasibleInclusion C (C+d) 2)
    (feasibleInclusion C (C+d) 3) (feasibleReflectedAPConstant C (C+d))
    (feasibleEulerProduct (C+d) 0 1) (feasibleReflectedAPReciprocal C (C+d))
    (harmonic (C+d) 1) hc hhC

theorem feasibleAP_secondMoment_surplus_limit (d : ℕ) :
    Tendsto (fun C : ℕ => feasibleCalibrationMean C (C+d) (fun R => ap C R ^ 2))
      atTop (𝓝 (1/5 : ℝ)) := by
  have h := (fixedSurplusZeroRisk_tendsto d).sub (feasibleDegreeRisk_surplus_zero_limit d)
  norm_num at h
  apply h.congr
  intro C
  rw [feasibleFullMSE_degreeRisk]
  ring

theorem feasibleFullAPVariance_surplus_limit (d : ℕ) :
    Tendsto (fun C : ℕ => feasibleFullAPVariance C (C+d)) atTop (𝓝 (4/45 : ℝ)) := by
  have h := (feasibleAP_secondMoment_surplus_limit d).sub ((feasibleAP_mean_surplus_limit d).pow 2)
  norm_num at h
  exact h

theorem feasibleFullAPVariance_surplus_eventually_pos (d : ℕ) :
    ∀ᶠ C : ℕ in atTop, 0 < feasibleFullAPVariance C (C+d) :=
  (feasibleFullAPVariance_surplus_limit d).eventually
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 4/45))

theorem feasibleFullR2_surplus_refined_unconditional (d : ℕ) {s : ℝ} (hs : s < 1 / 2) :
    Tendsto (fun C : ℕ => (C : ℝ) * (feasibleFullR2 C (C+d) s - feasibleFullR2 C (C+d) 0))
      atTop (𝓝 (-(15/8 : ℝ) * feasibleSurplusRefinedRisk d s)) :=
  feasibleFullR2_surplus_refined_limit d hs (feasibleFullAPVariance_surplus_limit d)

theorem feasibleFullEV_surplus_refined_unconditional (d : ℕ) {s : ℝ} (hs : s < 1 / 2) :
    Tendsto (fun C : ℕ => (C : ℝ) * (feasibleFullEV C (C+d) s - feasibleFullEV C (C+d) 0))
      atTop (𝓝 (-(15/8 : ℝ) * feasibleRefinedRisk s)) :=
  feasibleFullEV_surplus_refined_limit d hs (feasibleFullAPVariance_surplus_limit d)

end
end NRRGProportionalCutoff
