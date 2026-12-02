import NRRG.Calibration.Feasible.Harmonic.EulerSums

/-! Collection I — Phase III.5F.3B: exact equal-capacity antagonist objective. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

def feasibleAntagonistRisk (C : ℕ) (s : ℝ) : ℝ :=
  harmonic C (2 * s) / harmonic C s ^ 2 +
    (feasibleEulerSum C s - harmonic C (s + 1)) /
      ((C : ℝ) * harmonic C s)

def feasibleCenteredAntagonistRisk (C : ℕ) (s : ℝ) : ℝ :=
  (C : ℝ) * feasibleAntagonistRisk C s - harmonic C 1

theorem feasibleAntagonistRisk_zero (C : ℕ) (hC : 0 < C) :
    feasibleAntagonistRisk C 0 = harmonic C 1 / (C : ℝ) := by
  have hz : harmonic C 0 = (C : ℝ) := by
    unfold harmonic
    simp
  have hn : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  unfold feasibleAntagonistRisk
  rw [feasibleEulerSum_zero_degree]
  simp only [mul_zero, zero_add, hz]
  field_simp [hn]; ring

theorem feasibleAntagonistRisk_one (C : ℕ) (hC : 0 < C) :
    feasibleAntagonistRisk C 1 =
      harmonic C 2 / harmonic C 1 ^ 2 + harmonic C 1 / (2 * (C : ℝ)) -
        harmonic C 2 / (2 * (C : ℝ) * harmonic C 1) := by
  have hn : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  have hh : harmonic C 1 ≠ 0 := by
    rw [harmonic_eq_powerSum]
    exact ne_of_gt (powerSum_pos hC 1)
  unfold feasibleAntagonistRisk
  rw [feasibleEulerSum_one_degree]
  norm_num
  field_simp [hn, hh]; ring

theorem feasibleCenteredAntagonistRisk_zero (C : ℕ) (hC : 0 < C) :
    feasibleCenteredAntagonistRisk C 0 = 0 := by
  have hn : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  unfold feasibleCenteredAntagonistRisk
  rw [feasibleAntagonistRisk_zero C hC]
  field_simp [hn]; ring

theorem feasibleDegreeRisk_equalCapacity_antagonist (C : ℕ) (hC : 0 < C)
    (h1 : feasibleInclusion C C 1 = 1 / 2)
    (h2 : feasibleInclusion C C 2 = 1 / 3)
    (h3 : feasibleInclusion C C 3 = 1 / 4) (s : ℝ) :
    feasibleDegreeRisk C C s =
      -(1 / 6 : ℝ) - (1 + 2 * harmonic C 1) / (6 * (C : ℝ)) +
        feasibleAntagonistRisk C s / 6 := by
  have hn : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  have hh : harmonic C s ≠ 0 := by
    rw [harmonic_eq_powerSum]
    exact ne_of_gt (powerSum_pos hC s)
  rw [feasibleDegreeRisk_harmonic]
  unfold feasibleAPConstant feasibleAPHarmonicCoefficient feasibleAPReciprocalCoefficient
    feasibleAntagonistRisk
  rw [h1, h2, h3, div_self hh]
  field_simp [hn, hh]; ring

theorem feasibleFullMSE_equalCapacity_antagonist_le (C : ℕ) (hC : 0 < C)
    (h1 : feasibleInclusion C C 1 = 1 / 2)
    (h2 : feasibleInclusion C C 2 = 1 / 3)
    (h3 : feasibleInclusion C C 3 = 1 / 4) (s t : ℝ) :
    feasibleFullMSE C C s ≤ feasibleFullMSE C C t ↔
      feasibleCenteredAntagonistRisk C s ≤ feasibleCenteredAntagonistRisk C t := by
  rw [feasibleFullMSE_degreeRisk_le_iff,
    feasibleDegreeRisk_equalCapacity_antagonist C hC h1 h2 h3 s,
    feasibleDegreeRisk_equalCapacity_antagonist C hC h1 h2 h3 t]
  unfold feasibleCenteredAntagonistRisk
  have hp : (0 : ℝ) < C := by exact_mod_cast hC
  constructor
  · intro h
    have hst : feasibleAntagonistRisk C s ≤ feasibleAntagonistRisk C t := by linarith
    linarith [mul_le_mul_of_nonneg_left hst hp.le]
  · intro h
    have hm : (C : ℝ) * feasibleAntagonistRisk C s ≤
        (C : ℝ) * feasibleAntagonistRisk C t := by linarith
    have hst : feasibleAntagonistRisk C s ≤ feasibleAntagonistRisk C t := by
      by_contra hn
      have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hp
      exact (not_lt_of_ge hm) hlt
    linarith

end
end NRRGProportionalCutoff
