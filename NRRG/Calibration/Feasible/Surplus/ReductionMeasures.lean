import NRRG.Calibration.Feasible.Surplus.WeightedVariance
import NRRG.Calibration.Feasible.FixedSurplus.Global

/-! Collection I — IV.11C.2A: refined reduction-measure transfer. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

theorem feasibleFullResidualVariance_surplus_zero_limit (d : ℕ) :
    Tendsto (fun C : ℕ => feasibleFullResidualVariance C (C+d) 0)
      atTop (𝓝 (1/180 : ℝ)) := by
  have h := (fixedSurplusZeroRisk_tendsto d).sub
    ((feasibleFullResidualBias_surplus_limit d (by norm_num : (0 : ℝ) < 1)).pow 2)
  norm_num at h
  exact h

theorem feasibleFullResidualVariance_surplus_zero_eventually_pos (d : ℕ) :
    ∀ᶠ C : ℕ in atTop, 0 < feasibleFullResidualVariance C (C+d) 0 :=
  (feasibleFullResidualVariance_surplus_zero_limit d).eventually
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 1/180))

theorem feasibleFullV0_surplus_refined_limit (d : ℕ) {s : ℝ} (hs : s < 1 / 2) :
    Tendsto (fun C : ℕ => (C : ℝ) * feasibleFullV0 C (C+d) s)
      atTop (𝓝 (-30 * feasibleRefinedRisk s)) := by
  have h := (feasibleFullResidualVariance_surplus_refined_zero d hs).div
    ((feasibleFullResidualVariance_surplus_zero_limit d).const_mul (-6 : ℝ))
    (by norm_num)
  have he : feasibleRefinedRisk s / ((-6 : ℝ)*(1/180)) =
      -30 * feasibleRefinedRisk s := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [feasibleFullResidualVariance_surplus_zero_eventually_pos d] with C hC
  change (6 * (C : ℝ) * (feasibleFullResidualVariance C (C+d) s -
    feasibleFullResidualVariance C (C+d) 0)) / (-6 * feasibleFullResidualVariance C (C+d) 0) =
    (C : ℝ) * (1 - feasibleFullResidualVariance C (C+d) s / feasibleFullResidualVariance C (C+d) 0)
  field_simp [ne_of_gt hC]; ring

theorem feasibleFullR2_surplus_refined_limit (d : ℕ) {s : ℝ} (hs : s < 1 / 2)
    (hp : Tendsto (fun C : ℕ => feasibleFullAPVariance C (C+d)) atTop (𝓝 (4/45 : ℝ))) :
    Tendsto (fun C : ℕ => (C : ℝ) *
      (feasibleFullR2 C (C+d) s - feasibleFullR2 C (C+d) 0))
      atTop (𝓝 (-(15/8 : ℝ) * feasibleSurplusRefinedRisk d s)) := by
  have h := (feasibleFullMSE_surplus_refined_centered d hs).div
    (hp.const_mul (-6 : ℝ)) (by norm_num)
  have he : feasibleSurplusRefinedRisk d s / ((-6 : ℝ)*(4/45)) =
      -(15/8 : ℝ) * feasibleSurplusRefinedRisk d s := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [hp.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 4/45))] with C hC
  change (6 * (C : ℝ) * (feasibleFullMSE C (C+d) s -
    feasibleFullMSE C (C+d) 0)) / (-6 * feasibleFullAPVariance C (C+d)) =
    (C : ℝ) * ((1 - feasibleFullMSE C (C+d) s / feasibleFullAPVariance C (C+d)) -
      (1 - feasibleFullMSE C (C+d) 0 / feasibleFullAPVariance C (C+d)))
  field_simp [ne_of_gt hC]; ring

theorem feasibleFullEV_surplus_refined_limit (d : ℕ) {s : ℝ} (hs : s < 1 / 2)
    (hp : Tendsto (fun C : ℕ => feasibleFullAPVariance C (C+d)) atTop (𝓝 (4/45 : ℝ))) :
    Tendsto (fun C : ℕ => (C : ℝ) *
      (feasibleFullEV C (C+d) s - feasibleFullEV C (C+d) 0))
      atTop (𝓝 (-(15/8 : ℝ) * feasibleRefinedRisk s)) := by
  have h := (feasibleFullResidualVariance_surplus_refined_zero d hs).div
    (hp.const_mul (-6 : ℝ)) (by norm_num)
  have he : feasibleRefinedRisk s / ((-6 : ℝ)*(4/45)) =
      -(15/8 : ℝ) * feasibleRefinedRisk s := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [hp.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 4/45))] with C hC
  change (6 * (C : ℝ) * (feasibleFullResidualVariance C (C+d) s -
    feasibleFullResidualVariance C (C+d) 0)) / (-6 * feasibleFullAPVariance C (C+d)) =
    (C : ℝ) * ((1 - feasibleFullResidualVariance C (C+d) s / feasibleFullAPVariance C (C+d)) -
      (1 - feasibleFullResidualVariance C (C+d) 0 / feasibleFullAPVariance C (C+d)))
  field_simp [ne_of_gt hC]; ring

end
end NRRGProportionalCutoff
