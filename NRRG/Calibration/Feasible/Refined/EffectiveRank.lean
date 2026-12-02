import NRRG.Calibration.Feasible.Refined.Degree

/-! Collection I — Phase III.5F.4A.3: effective-rank geometry and stability. -/
namespace NRRGProportionalCutoff
noncomputable section

def feasibleRefinedEffectiveRank (s : ℝ) : ℝ :=
  (1 - 2*s) / (1-s)^2

theorem feasibleRefinedEffectiveRank_coordinate {s : ℝ} (hs : s < 1 / 2) :
    feasibleRefinedEffectiveRank s = 1 - feasibleRefinedCoordinate s ^ 2 := by
  have h : 1-s ≠ 0 := by linarith
  unfold feasibleRefinedEffectiveRank feasibleRefinedCoordinate
  field_simp [h]
  ring

theorem feasibleRefinedEffectiveRank_bounds {s : ℝ} (hs : s < 1 / 2) :
    0 < feasibleRefinedEffectiveRank s ∧ feasibleRefinedEffectiveRank s ≤ 1 := by
  rw [feasibleRefinedEffectiveRank_coordinate hs]
  obtain ⟨ha, hb⟩ := feasibleRefinedCoordinate_mem hs
  have hp := mul_pos (show 0 < 1 + feasibleRefinedCoordinate s by linarith)
    (show 0 < 1 - feasibleRefinedCoordinate s by linarith)
  constructor <;> nlinarith [sq_nonneg (feasibleRefinedCoordinate s)]

theorem feasibleRefinedEffectiveRank_reflection {s : ℝ} (hs : s < 1 / 2) :
    feasibleRefinedEffectiveRank (feasibleRefinedReflection s) = feasibleRefinedEffectiveRank s :=
        by
  rw [feasibleRefinedEffectiveRank_coordinate (feasibleRefinedReflection_mem hs),
    feasibleRefinedReflection_coordinate hs, neg_sq, feasibleRefinedEffectiveRank_coordinate hs]

theorem feasibleRefinedEffectiveRank_fiber {s t : ℝ} (hs : s < 1 / 2) (ht : t < 1 / 2) :
    feasibleRefinedEffectiveRank s = feasibleRefinedEffectiveRank t ↔
      t = s ∨ t = feasibleRefinedReflection s := by
  constructor
  · rw [feasibleRefinedEffectiveRank_coordinate hs, feasibleRefinedEffectiveRank_coordinate ht]
    intro h
    have hp : (feasibleRefinedCoordinate t - feasibleRefinedCoordinate s) *
        (feasibleRefinedCoordinate t + feasibleRefinedCoordinate s) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with ha | hb
    · left
      have he : feasibleRefinedCoordinate t = feasibleRefinedCoordinate s := by linarith
      rw [← feasibleRefinedInverse_coordinate ht, he, feasibleRefinedInverse_coordinate hs]
    · right
      have he : feasibleRefinedCoordinate t = -feasibleRefinedCoordinate s := by linarith
      rw [← feasibleRefinedInverse_coordinate ht, he, ← feasibleRefinedReflection_eq hs]
  · rintro (rfl | rfl)
    · rfl
    · exact (feasibleRefinedEffectiveRank_reflection hs).symm

theorem feasibleRefinedEffectiveRank_equilibrium {s : ℝ} (hs : s < 1 / 2)
    (he : 2 * s * (1 - s) ^ 3 = (1 - 2 * s) ^ 2) :
    feasibleRefinedEffectiveRank s ^ 4 + 4 * feasibleRefinedEffectiveRank s - 4 = 0 := by
  have hb := (feasibleRefinedBalance_degree hs).2 he
  unfold feasibleRefinedBalance at hb
  rw [feasibleRefinedEffectiveRank_coordinate hs]
  have hh : (1 - feasibleRefinedCoordinate s ^ 2)^2 = 2 * feasibleRefinedCoordinate s := by linarith
  rw [show (1 - feasibleRefinedCoordinate s ^ 2)^4 =
    ((1 - feasibleRefinedCoordinate s ^ 2)^2)^2 by ring, hh]
  ring

theorem feasibleRefinedRatioRisk_quadratic {u v : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : -1 < v) (hv1 : v < 1)
    (he : feasibleRefinedBalance u = 0) :
    (v-u)^2 ≤ feasibleRefinedRatioRisk v - feasibleRefinedRatioRisk u := by
  have hu : 0 < 1-u^2 := by nlinarith [mul_pos hu0 (sub_pos.mpr hu1)]
  have hv : 0 < 1-v^2 := by
    nlinarith [mul_pos (show 0 < 1-v by linarith) (show 0 < 1+v by linarith)]
  unfold feasibleRefinedBalance at he
  have hq : 1/4 < u := by
    by_contra hn
    have hle : u ≤ 1/4 := le_of_not_gt hn
    have hsq : u^2 ≤ 1/16 := by nlinarith [mul_nonneg hu0.le (sub_nonneg.mpr hle)]
    nlinarith [sq_nonneg (u^2), he]
  have hc : 0 ≤ v^2+v+u := by nlinarith [sq_nonneg (v+1/2)]
  have hd : (1-v^2)*(1-u^2) ≤ 1+(v+u)*(1-u^2) := by
    nlinarith [mul_nonneg hc hu.le, sq_nonneg u]
  rw [feasibleRefinedRatioRisk_gap hu0 hu1 hv0 hv1 he]
  apply (le_div_iff₀ (mul_pos hv hu)).2
  exact mul_le_mul_of_nonneg_left hd (sq_nonneg (v-u))

end
end NRRGProportionalCutoff
