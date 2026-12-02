import NRRG.Calibration.Feasible.Surplus.CoercivityFoundations

/-! Collection I — Phase III.5F.4D.5A.2: actual-risk global coercivity. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology BigOperators
noncomputable section

/-- Coefficient bounds valid eventually for each fixed surplus. -/
theorem feasibleSurplusCoercivity_coefficients (d : ℕ) :
    ∀ᶠ C : ℕ in atTop,
      7/4 ≤ 6*feasibleInclusion C (C+d) 2 ∧
      6*feasibleInclusion C (C+d) 2 ≤ 6 ∧
      0 ≤ 12*(feasibleReflectedAPConstant C (C+d)/(C : ℝ)) ∧
      12*(feasibleReflectedAPConstant C (C+d)/(C : ℝ)) ≤ 13/4 ∧
      1/2 ≤ 6*(feasibleInclusion C (C+d) 1-feasibleInclusion C (C+d) 2) ∧
      6*(feasibleInclusion C (C+d) 1-feasibleInclusion C (C+d) 2) ≤ 2 ∧
      0 ≤ 12*feasibleAPHarmonicCoefficient C (C+d) ∧
      12*feasibleAPHarmonicCoefficient C (C+d) ≤ 2 ∧
      |12*feasibleReflectedAPReciprocal C (C+d)| ≤ 1 := by
  filter_upwards [Metric.tendsto_nhds.1 (feasibleSurplusInclusion_two d) (1/24) (by norm_num),
    Metric.tendsto_nhds.1 (feasibleSurplusReflectedConstant_tendsto d) (1/48) (by norm_num),
    Metric.tendsto_nhds.1 (feasibleSurplusConcentrationCoefficient_tendsto d) (1/2) (by norm_num),
    Metric.tendsto_nhds.1 (feasibleSurplusCompensationCoefficient_tendsto d) (1/2) (by norm_num),
    Metric.tendsto_nhds.1 (feasibleSurplusReciprocalCoefficient_tendsto d) (1/12)
        (by norm_num)] with C hp hr ha hb hj
  simp only [Real.dist_eq, sub_zero] at hp hr ha hb hj
  have hp' := abs_lt.mp hp
  have hr' := abs_lt.mp hr
  have ha' := abs_lt.mp ha
  have hb' := abs_lt.mp hb
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_⟩
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
  linarith

/-- Global lower bound for the centered scaled actual risk. -/
theorem feasibleFullMSE_surplus_coercive (d : ℕ) :
    ∀ᶠ C : ℕ in atTop, ∀ s : ℝ,
      let Q := ((C+d : ℕ) : ℝ)*(harmonic (C+d) (2*s)/harmonic C s^2)
      Q/4-5*Real.sqrt Q-(24*(d : ℝ)+6) ≤
        6*(C : ℝ)*(feasibleFullMSE C (C+d) s-feasibleFullMSE C (C+d) 0) := by
  filter_upwards [feasibleSurplusCoercivity_coefficients d,
    eventually_ge_atTop (max d 1)] with C hc hC
  obtain ⟨hp,hp',hr,hr',ha,ha',hb,hb',hj⟩ := hc
  intro s
  dsimp only
  have hCn : 0 < C := by omega
  have hcr : 0 < (C : ℝ) := by exact_mod_cast hCn
  have hdr : (d : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show d ≤ C by omega)
  have hH : 0 < harmonic C s := by
    rw [harmonic_eq_powerSum]
    exact powerSum_pos hCn s
  have hK : 0 < harmonic (C+d) (2*s) := by
    rw [harmonic_eq_powerSum]
    exact powerSum_pos (by omega) (2*s)
  have hz (n : ℕ) : harmonic n 0 = (n : ℝ) := by
    rw [harmonic_eq_powerSum]
    simp [powerSum]
  let A := harmonic (C+d) s / harmonic C s
  let A0 := harmonic (C+d) 0 / harmonic C 0
  let Q := ((C+d : ℕ) : ℝ)*(harmonic (C+d) (2*s)/harmonic C s^2)
  let q := (C : ℝ)*(harmonic (C+d) (2*s)/harmonic C s^2)
  let B := feasibleEulerProduct (C+d) s 1 / harmonic C s
  let B0 := feasibleEulerProduct (C+d) 0 1 / harmonic C 0
  let J := harmonic (C+d) (s+1)/harmonic C s
  let J0 := harmonic (C+d) (0+1)/harmonic C 0
  have hA : 1 ≤ A := feasibleSurplusAmplitude_ge_one C d hCn s
  have hA0 : A0 = 1+(d : ℝ)/(C : ℝ) := by
    dsimp [A0]
    rw [hz, hz, Nat.cast_add, add_div, div_self hcr.ne']
  have hA01 : 1 ≤ A0 := feasibleSurplusAmplitude_ge_one C d hCn 0
  have hA02 : A0 ≤ 2 := by
    rw [hA0]
    have h := (div_le_iff₀ hcr).2 (show (d : ℝ) ≤ 1*(C : ℝ) by simpa using hdr)
    linarith
  have hslope : 12*(feasibleReflectedAPConstant C (C+d)/(C : ℝ)) ≤
      (6*feasibleInclusion C (C+d) 2)*(1+A0) := by
    nlinarith [mul_nonneg (show 0 ≤ 6*feasibleInclusion C (C+d) 2 by linarith)
        (sub_nonneg.mpr hA01)]
  have hT := feasibleSurplusAmplitudeTerm_lower hcr (Nat.cast_nonneg d) hA hA0 hA02
    (show 0 ≤ 6*feasibleInclusion C (C+d) 2 by linarith) hp' hr hslope
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqQ : Q ≤ 2*q := by
    dsimp [Q,q]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hdr)
      (show 0 ≤ harmonic (C+d) (2*s)/harmonic C s^2 by positivity)]
  have hAsq : A^2 ≤ Q := feasibleSurplusAmplitude_sq_le C d hCn s
  have hsqrt := Real.sq_sqrt hQ
  have hsqrt0 := Real.sqrt_nonneg Q
  have hAs : A ≤ Real.sqrt Q := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < A+Real.sqrt Q by linarith)]
  have hB : B ≤ 2*Real.sqrt Q := feasibleSurplusCompensation_sqrt_le C d hCn s
  have hB0 : 0 ≤ B0 := by
    dsimp [B0]
    rw [hz]
    apply div_nonneg _ hcr.le
    unfold feasibleEulerProduct
    apply Finset.sum_nonneg
    intro i _
    rw [hz]
    positivity
  have hJ : 0 ≤ J ∧ J ≤ A := feasibleSurplusReciprocal_le C d hCn s
  have hJ0 : 0 ≤ J0 ∧ J0 ≤ A0 := feasibleSurplusReciprocal_le C d hCn 0
  have hq0 : (C : ℝ)*(harmonic (C+d) (2*0)/harmonic C 0^2) = A0 := by
    rw [mul_zero, hz, hz]
    dsimp [A0]
    rw [hz, hz]
    field_simp [hcr.ne']
  have hconc : Q/4-4 ≤ 6*(feasibleInclusion C (C+d) 1-feasibleInclusion C (C+d) 2)*(q-A0) := by
    nlinarith [mul_nonneg (show 0 ≤ 6*(feasibleInclusion C (C+d) 1-feasibleInclusion C (C+d) 2)-1/2
        by linarith) hq,
      mul_nonneg (show 0 ≤ 6*(feasibleInclusion C (C+d) 1-feasibleInclusion C (C+d) 2) by linarith)
          (show 0 ≤ 2-A0 by linarith)]
  have hcomp : -4*Real.sqrt Q ≤ -(12*feasibleAPHarmonicCoefficient C (C+d))*(B-B0) := by
    nlinarith [mul_nonneg hb (show 0 ≤ 2*Real.sqrt Q-B+B0 by linarith),
      mul_nonneg (show 0 ≤ 2-12*feasibleAPHarmonicCoefficient C (C+d) by linarith) hsqrt0]
  have hj' := abs_le.mp hj
  have hrec : -Real.sqrt Q-2 ≤ -(12*feasibleReflectedAPReciprocal C (C+d))*(J-J0) := by
    have h1 := mul_nonneg (show 0 ≤ 1-12*feasibleReflectedAPReciprocal C (C+d) by linarith) hJ.1
    have h2 := mul_nonneg (show 0 ≤ 1+12*feasibleReflectedAPReciprocal C (C+d) by linarith) hJ0.1
    nlinarith [hJ.2, hJ0.2]
  rw [feasibleFullMSE_reflected_scaled_difference C (C+d) hCn s 0, hq0]
  change Q/4-5*Real.sqrt Q-(24*(d : ℝ)+6) ≤
    (6*(C : ℝ)*feasibleInclusion C (C+d) 2*(A+A0)-12*feasibleReflectedAPConstant C (C+d))*(A-A0) +
    6*(feasibleInclusion C (C+d) 1-feasibleInclusion C (C+d) 2)*(q-A0) -
    12*feasibleAPHarmonicCoefficient C (C+d)*(B-B0) -
    12*feasibleReflectedAPReciprocal C (C+d)*(J-J0)
  have hTe : (C : ℝ)*(6*feasibleInclusion C (C+d) 2*(A+A0)-12*(feasibleReflectedAPConstant C
      (C+d)/(C : ℝ)))*(A-A0) =
      (6*(C : ℝ)*feasibleInclusion C (C+d) 2*(A+A0)-12*feasibleReflectedAPConstant C (C+d))*(A-A0)
          := by
    field_simp [hcr.ne']
  rw [hTe] at hT
  linarith

/-- Bounded actual-risk sublevels have uniformly bounded concentration. -/
theorem feasibleFullMSE_surplus_concentration_sublevel (d : ℕ) (M : ℝ) :
    ∀ᶠ C : ℕ in atTop, ∀ s : ℝ,
      6*(C : ℝ)*(feasibleFullMSE C (C+d) s-feasibleFullMSE C (C+d) 0) ≤ M →
      ((C+d : ℕ) : ℝ)*(harmonic (C+d) (2*s)/harmonic C s^2) ≤
        8*(M+24*(d : ℝ)+56) := by
  filter_upwards [feasibleFullMSE_surplus_coercive d, eventually_ge_atTop (1 : ℕ)] with C h hC
  intro s hs
  have hp : 0 < harmonic (C+d) (2*s) := by
    rw [harmonic_eq_powerSum]
    exact powerSum_pos (by omega) (2*s)
  have hQ : 0 ≤ ((C+d : ℕ) : ℝ)*(harmonic (C+d) (2*s)/harmonic C s^2) := by positivity
  have hh := feasibleSurplusConcentration_le_of_lower hQ (h s) hs
  linarith

end
end NRRGProportionalCutoff
