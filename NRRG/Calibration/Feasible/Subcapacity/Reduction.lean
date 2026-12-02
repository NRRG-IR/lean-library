import NRRG.Calibration.Feasible.Benchmark.Optimality
import NRRG.Calibration.Feasible.Risk.CanonicalEquilibrium

/-! Collection I — Phase IV.10A: limiting subcapacity bias and centered risk. -/
namespace NRRGProportionalCutoff
noncomputable section

def feasibleSubcapacityBias (κ s : ℝ) : ℝ :=
  feasibleLimitTotal κ s / 2 - κ / 3

def feasibleSubcapacityCenteredRisk (κ s : ℝ) : ℝ :=
  feasibleSubcapacityRisk κ s - feasibleSubcapacityBias κ s ^ 2

theorem feasibleSubcapacityCenteredRisk_eq (κ s : ℝ) :
    feasibleSubcapacityCenteredRisk κ s = κ^2/180 +
      (feasibleLimitTotal κ s - κ)^2/12 + feasibleLimitSquareMass s/6 := by
  unfold feasibleSubcapacityCenteredRisk feasibleSubcapacityBias feasibleSubcapacityRisk
  ring

theorem feasibleSubcapacityCenteredRisk_lower (κ s : ℝ) :
    κ^2/180 ≤ feasibleSubcapacityCenteredRisk κ s := by
  rw [feasibleSubcapacityCenteredRisk_eq]
  have h := feasibleLimitSquareMass_nonneg s
  nlinarith [sq_nonneg (feasibleLimitTotal κ s - κ)]

theorem feasibleSubcapacityCenteredRisk_zero (κ : ℝ) :
    feasibleSubcapacityCenteredRisk κ 0 = κ^2/180 := by
  rw [feasibleSubcapacityCenteredRisk_eq]
  norm_num [feasibleLimitTotal, feasibleLimitSquareMass, Real.rpow_one]

theorem feasibleSubcapacityCenteredRisk_canonical {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1) :
    feasibleSubcapacityCenteredRisk κ (feasibleCanonicalDegree κ) = 31*κ^2/2880 := by
  rw [feasibleSubcapacityCenteredRisk_eq, feasibleCanonicalDegree_amplitude hκ hκ1]
  have hs := feasibleCanonicalDegree_neg hκ hκ1
  rw [feasibleLimitSquareMass, ite_eq_left (by linarith : feasibleCanonicalDegree κ ≤ 1)]
  ring

theorem feasibleSubcapacityCenteredRisk_separation {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1) :
    feasibleSubcapacityCenteredRisk κ 0 <
      feasibleSubcapacityCenteredRisk κ (feasibleCanonicalDegree κ) := by
  rw [feasibleSubcapacityCenteredRisk_zero, feasibleSubcapacityCenteredRisk_canonical hκ hκ1]
  nlinarith [sq_pos_of_pos hκ]

theorem feasibleSubcapacityRisk_separation {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1) :
    feasibleSubcapacityRisk κ (feasibleCanonicalDegree κ) < feasibleSubcapacityRisk κ 0 := by
  rw [feasibleSubcapacityRisk_canonical hκ hκ1, feasibleSubcapacityRisk_zero]
  nlinarith [sq_pos_of_pos hκ]

theorem feasibleSubcapacityCenteredRisk_eq_floor_iff {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1) (s : ℝ) :
    feasibleSubcapacityCenteredRisk κ s = κ^2/180 ↔ s = 0 := by
  constructor
  · intro h
    rw [feasibleSubcapacityCenteredRisk_eq] at h
    have hv := feasibleLimitSquareMass_nonneg s
    have hz : (feasibleLimitTotal κ s - κ)^2 = 0 := by
      nlinarith [sq_nonneg (feasibleLimitTotal κ s - κ)]
    have ha : feasibleLimitTotal κ s = κ := by nlinarith
    have hs : s < 1 := by
      by_contra hn
      rw [feasibleLimitTotal, ite_eq_right hn] at ha
      linarith
    rw [feasibleLimitTotal, ite_eq_left hs] at ha
    have hl := congrArg Real.log ha
    rw [Real.log_rpow hκ] at hl
    have hm : s * Real.log κ = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_right (ne_of_lt (Real.log_neg hκ hκ1))
  · rintro rfl
    exact feasibleSubcapacityCenteredRisk_zero κ

end
end NRRGProportionalCutoff
