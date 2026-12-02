import NRRG.Calibration.Feasible.Risk.AntagonistRisk

/-! Collection I — Phase III.5F.3B.2: exact relative risk. -/
namespace NRRGProportionalCutoff
noncomputable section

theorem feasibleCenteredAntagonistRisk_difference (C : ℕ) (s t : ℝ) :
    feasibleCenteredAntagonistRisk C s - feasibleCenteredAntagonistRisk C t =
      (C : ℝ) * (feasibleAntagonistRisk C s - feasibleAntagonistRisk C t) := by
  unfold feasibleCenteredAntagonistRisk
  ring

theorem feasibleCenteredAntagonistRisk_relative (C : ℕ) (hC : 0 < C) (s : ℝ) :
    feasibleCenteredAntagonistRisk C s =
      (C : ℝ) * (feasibleAntagonistRisk C s - feasibleAntagonistRisk C 0) := by
  have h := feasibleCenteredAntagonistRisk_difference C s 0
  rw [feasibleCenteredAntagonistRisk_zero C hC, sub_zero] at h
  exact h

theorem feasibleFullMSE_equalCapacity_scaled_difference (C : ℕ) (hC : 0 < C)
    (h1 : feasibleInclusion C C 1 = 1 / 2)
    (h2 : feasibleInclusion C C 2 = 1 / 3)
    (h3 : feasibleInclusion C C 3 = 1 / 4) (s t : ℝ) :
    6 * (C : ℝ) * (feasibleFullMSE C C s - feasibleFullMSE C C t) =
      feasibleCenteredAntagonistRisk C s - feasibleCenteredAntagonistRisk C t := by
  rw [feasibleFullMSE_degreeRisk_difference,
    feasibleDegreeRisk_equalCapacity_antagonist C hC h1 h2 h3 s,
    feasibleDegreeRisk_equalCapacity_antagonist C hC h1 h2 h3 t,
    feasibleCenteredAntagonistRisk_difference]
  ring

theorem feasibleCenteredAntagonistRisk_actual_relative (C : ℕ) (hC : 0 < C)
    (h1 : feasibleInclusion C C 1 = 1 / 2)
    (h2 : feasibleInclusion C C 2 = 1 / 3)
    (h3 : feasibleInclusion C C 3 = 1 / 4) (s : ℝ) :
    feasibleCenteredAntagonistRisk C s =
      6 * (C : ℝ) * (feasibleFullMSE C C s - feasibleFullMSE C C 0) := by
  have h := feasibleFullMSE_equalCapacity_scaled_difference C hC h1 h2 h3 s 0
  rw [feasibleCenteredAntagonistRisk_zero C hC, sub_zero] at h
  exact h.symm

theorem feasibleCenteredAntagonistRisk_harmonic (C : ℕ) (hC : 0 < C) (s : ℝ) :
    feasibleCenteredAntagonistRisk C s =
      (C : ℝ) * (harmonic C (2 * s) / harmonic C s ^ 2) +
      (feasibleEulerSum C s - harmonic C (s + 1)) / harmonic C s - harmonic C 1 := by
  have hn : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  have hh : harmonic C s ≠ 0 := by
    rw [harmonic_eq_powerSum]
    exact ne_of_gt (powerSum_pos hC s)
  unfold feasibleCenteredAntagonistRisk feasibleAntagonistRisk
  field_simp [hn, hh]

end
end NRRGProportionalCutoff
