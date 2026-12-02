import NRRG.Calibration.Feasible.Refined.Consistency

/-! Collection I — Phase III.5F.4D.1: exact surplus refined risk decomposition. -/
namespace NRRGProportionalCutoff
noncomputable section

/-- The coefficient of the normalized total harmonic mass after Euler reflection. -/
def feasibleReflectedAPConstant (C K : ℕ) : ℝ :=
  feasibleInclusion C K 3 * (K : ℝ) +
    feasibleAPHarmonicCoefficient C K * (1 + harmonic K 1)

/-- Residual reciprocal coefficient after Euler reflection. -/
def feasibleReflectedAPReciprocal (C K : ℕ) : ℝ :=
  feasibleAPReciprocalCoefficient C K - feasibleAPHarmonicCoefficient C K

theorem feasibleDegreeRisk_reflected_general (C K : ℕ) (s : ℝ) :
    feasibleDegreeRisk C K s =
      feasibleInclusion C K 2 * (harmonic K s / harmonic C s)^2 +
      (feasibleInclusion C K 1 - feasibleInclusion C K 2) *
        (harmonic K (2*s) / harmonic C s^2) -
      2 * ((feasibleReflectedAPConstant C K * harmonic K s +
        feasibleAPHarmonicCoefficient C K * feasibleEulerProduct K s 1 +
        feasibleReflectedAPReciprocal C K * harmonic K (s+1)) /
        ((C : ℝ) * harmonic C s)) := by
  rw [feasibleDegreeRisk_harmonic]
  have h : feasibleEulerSum K s = harmonic K 1 * harmonic K s +
      harmonic K (s+1) - feasibleEulerProduct K s 1 := by
    linarith only [feasibleEulerSum_reflection K s]
  rw [h]
  unfold feasibleReflectedAPConstant feasibleReflectedAPReciprocal feasibleAPConstant
  unfold feasibleAPHarmonicCoefficient
  ring

/-- Exact scaled pairwise risk, with the amplitude difference factored out. -/
theorem feasibleFullMSE_reflected_scaled_difference (C K : ℕ)
    (hC : 0 < C) (s t : ℝ) :
    6 * (C : ℝ) * (feasibleFullMSE C K s - feasibleFullMSE C K t) =
      (6 * (C : ℝ) * feasibleInclusion C K 2 *
        (harmonic K s / harmonic C s + harmonic K t / harmonic C t) -
        12 * feasibleReflectedAPConstant C K) *
        (harmonic K s / harmonic C s - harmonic K t / harmonic C t) +
      6 * (feasibleInclusion C K 1 - feasibleInclusion C K 2) *
        ((C : ℝ) * (harmonic K (2*s) / harmonic C s^2) -
          (C : ℝ) * (harmonic K (2*t) / harmonic C t^2)) -
      12 * feasibleAPHarmonicCoefficient C K *
        (feasibleEulerProduct K s 1 / harmonic C s -
          feasibleEulerProduct K t 1 / harmonic C t) -
      12 * feasibleReflectedAPReciprocal C K *
        (harmonic K (s+1) / harmonic C s -
          harmonic K (t+1) / harmonic C t) := by
  rw [feasibleFullMSE_degreeRisk_difference, feasibleDegreeRisk_reflected_general,
    feasibleDegreeRisk_reflected_general]
  have hc : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  have hs : harmonic C s ≠ 0 := by
    rw [harmonic_eq_powerSum]
    exact ne_of_gt (powerSum_pos hC s)
  have ht : harmonic C t ≠ 0 := by
    rw [harmonic_eq_powerSum]
    exact ne_of_gt (powerSum_pos hC t)
  field_simp [hc, hs, ht]; ring

end
end NRRGProportionalCutoff
