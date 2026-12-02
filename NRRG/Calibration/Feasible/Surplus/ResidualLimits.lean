import NRRG.Calibration.Feasible.Surplus.InclusionLimits

/-! Collection I — Phase III.5F.4D.3C.2: residual and amplitude coefficients. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology BigOperators
noncomputable section

theorem feasibleSurplusReciprocal_le (C d : ℕ) (hC : 0 < C) (s : ℝ) :
    0 ≤ harmonic (C+d) (s+1) / harmonic C s ∧
      harmonic (C+d) (s+1) / harmonic C s ≤ harmonic (C+d) s / harmonic C s := by
  simp only [harmonic_eq_powerSum]
  have hp := powerSum_pos hC s
  constructor
  · exact div_nonneg (powerSum_pos (by omega : 0 < C+d) (s+1)).le hp.le
  · apply div_le_div_of_nonneg_right _ hp.le
    unfold powerSum
    apply Finset.sum_le_sum
    intro i hi
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith)

theorem feasibleSurplusReciprocalResidual_uniform (d : ℕ) {a b : ℝ}
    (hab : a ≤ b) (hb : b < 1) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ C ≥ N, ∀ s : ℝ, a ≤ s → s ≤ b →
      |feasibleReflectedAPReciprocal C (C+d) *
        (harmonic (C+d) (s+1) / harmonic C s)| < e := by
  intro e he
  obtain ⟨J,hJ⟩ := feasibleSurplusAmplitude_uniform d hab hb 1 (by norm_num)
  obtain ⟨L,hL⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 (feasibleSurplusReciprocalCoefficient_tendsto d)
      (e/2) (by positivity))
  refine ⟨max J (max L 1), ?_⟩
  intro C hC s hs ht
  have hA := hJ C (by omega) s hs ht
  have hD := hL C (by omega)
  rw [Real.dist_eq, sub_zero] at hD
  obtain ⟨h0,h1⟩ := feasibleSurplusReciprocal_le C d (by omega) s
  have h2 : harmonic (C+d) (s+1) / harmonic C s ≤ 2 := by
    linarith [(abs_lt.mp hA).2]
  rw [abs_mul, abs_of_nonneg h0]
  calc
    _ ≤ |feasibleReflectedAPReciprocal C (C+d)| * 2 :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ < e := by linarith

theorem feasibleHarmonic_one_average_tendsto :
    Tendsto (fun C : ℕ => harmonic C 1 / (C : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hsmall := Real.tendsto_harmonic_sub_log.div_atTop hn
  have hh := hsmall.add hlog
  simp only [zero_add] at hh
  apply hh.congr
  intro n
  change ((_root_.harmonic n : ℝ) - Real.log (n : ℝ)) / (n : ℝ) +
    Real.log (n : ℝ) / (n : ℝ) = harmonic n 1 / (n : ℝ)
  rw [← add_div, sub_add_cancel, harmonic_eq_powerSum]
  rw [← partialPower_one]
  rfl

theorem feasibleSurplusReflectedConstant_tendsto (d : ℕ) :
    Tendsto (fun C : ℕ => feasibleReflectedAPConstant C (C+d) / (C : ℝ))
      atTop (𝓝 (1/4 : ℝ)) := by
  have hk : Tendsto (fun C : ℕ => C+d) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with C hC
    omega
  have hr := fixedSurplusCutoffRatio_tendsto d
  have hh := (feasibleHarmonic_one_average_tendsto.comp hk).mul hr
  have hz : Tendsto (fun C : ℕ => (1 : ℝ)/(C : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb := (feasibleSurplusInclusion_two d).sub (feasibleSurplusInclusion_three d)
  have h := ((feasibleSurplusInclusion_three d).mul hr).add (hb.mul (hz.add hh))
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  have hc : (C : ℝ) ≠ 0 := by exact_mod_cast (by omega : C ≠ 0)
  have hk' : (C : ℝ) + (d : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
    have hd : (0 : ℝ) ≤ (d : ℝ) := by positivity
    exact ne_of_gt (add_pos_of_pos_of_nonneg hpos hd)
  change feasibleInclusion C (C+d) 3 * (((C : ℝ)+(d : ℝ))/(C : ℝ)) +
    (feasibleInclusion C (C+d) 2 - feasibleInclusion C (C+d) 3) *
      ((C : ℝ)⁻¹ + (harmonic (C+d) 1 / ((C : ℝ)+(d : ℝ))) *
        (((C : ℝ)+(d : ℝ))/(C : ℝ))) = _
  unfold feasibleReflectedAPConstant feasibleAPHarmonicCoefficient
  rw [Nat.cast_add]
  field_simp [hc, hk']

theorem feasibleSurplusAmplitudeCoefficient_tendsto (d : ℕ) {s t : ℝ}
    (hs : s < 1) (ht : t < 1) :
    Tendsto (fun C : ℕ => 6*feasibleInclusion C (C+d) 2 *
      (harmonic (C+d) s / harmonic C s + harmonic (C+d) t / harmonic C t) -
      12*(feasibleReflectedAPConstant C (C+d) / (C : ℝ))) atTop (𝓝 1) := by
  have ha (v : ℝ) (hv : v < 1) :
      Tendsto (fun C : ℕ => harmonic (C+d) v / harmonic C v) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro e he
    obtain ⟨N,hN⟩ := feasibleSurplusAmplitude_uniform d (le_refl v) hv e he
    filter_upwards [eventually_ge_atTop N] with C hC
    rw [Real.dist_eq]
    exact hN C hC v (le_refl v) (le_refl v)
  have h := (((tendsto_const_nhds (x := (6 : ℝ))).mul
    (feasibleSurplusInclusion_two d)).mul ((ha s hs).add (ha t ht))).sub
    ((tendsto_const_nhds (x := (12 : ℝ))).mul (feasibleSurplusReflectedConstant_tendsto d))
  norm_num at h
  exact h

end
end NRRGProportionalCutoff
