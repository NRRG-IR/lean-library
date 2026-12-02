import NRRG.Calibration.Feasible.Subcapacity.APVariance
import NRRG.Calibration.Feasible.Surplus.RefinedRisk

/-! Collection I — IV.11A: refined near-capacity centered-risk transfer. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology BigOperators
noncomputable section

theorem feasibleFullNRRG_mean_inclusion (C K : ℕ) (s : ℝ) :
    feasibleCalibrationMean C K (fullCapacityNRRG C s) =
      feasibleInclusion C K 1 * feasibleFullTotal C K s := by
  rw [feasible_fullNRRG_mean_exact]
  unfold feasibleFullTotal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.card_singleton]

theorem feasibleFullResidualBias_eq_means (C K : ℕ) (s : ℝ) :
    feasibleFullResidualBias C K s =
      feasibleCalibrationMean C K (fullCapacityNRRG C s) -
      feasibleCalibrationMean C K (ap C) := by
  unfold feasibleFullResidualBias feasibleCalibrationMean finiteCalibrationMean
  simp only [maskMean_sub, Finset.sum_sub_distrib, sub_div]

theorem feasibleFullResidualBias_surplus_scaled_difference (d : ℕ) {s t : ℝ}
    (hs : s < 1) (ht : t < 1) :
    Tendsto (fun C : ℕ => (C : ℝ) *
      (feasibleFullResidualBias C (C+d) s - feasibleFullResidualBias C (C+d) t))
      atTop (𝓝 (-(d : ℝ)*(s-t)/2)) := by
  have h := (feasibleSurplusInclusion_one d).mul
    ((feasibleSurplusAmplitude_refined d hs).sub (feasibleSurplusAmplitude_refined d ht))
  have he : (1/2 : ℝ)*((d : ℝ)*(1-s)-(d : ℝ)*(1-t)) = -(d : ℝ)*(s-t)/2 := by ring
  rw [he] at h
  apply h.congr
  intro C
  rw [feasibleFullResidualBias_eq_means, feasibleFullResidualBias_eq_means,
    feasibleFullNRRG_mean_inclusion, feasibleFullNRRG_mean_inclusion,
    feasibleFullTotal_eq, feasibleFullTotal_eq]
  ring

theorem feasibleFullResidualVariance_surplus_refined_pairwise (d : ℕ) {s t : ℝ}
    (hs : s < 1 / 2) (ht : t < 1 / 2)
    (hb : Tendsto (fun C : ℕ => feasibleFullResidualBias C (C+d) s +
      feasibleFullResidualBias C (C+d) t) atTop (𝓝 (1/3 : ℝ))) :
    Tendsto (fun C : ℕ => 6*(C : ℝ)*
      (feasibleFullResidualVariance C (C+d) s - feasibleFullResidualVariance C (C+d) t))
      atTop (𝓝 (feasibleRefinedRisk s - feasibleRefinedRisk t)) := by
  have hd := feasibleFullResidualBias_surplus_scaled_difference d
    (show s < 1 by linarith) (show t < 1 by linarith)
  have h := (feasibleFullMSE_surplus_refined_pairwise d hs ht).sub
    ((tendsto_const_nhds (x := (6 : ℝ))).mul (hd.mul hb))
  have he : feasibleSurplusRefinedRisk d s - feasibleSurplusRefinedRisk d t -
      6 * (-(d : ℝ)*(s-t)/2 * (1/3)) = feasibleRefinedRisk s - feasibleRefinedRisk t := by
    unfold feasibleSurplusRefinedRisk
    ring
  rw [he] at h
  apply h.congr
  intro C
  unfold feasibleFullResidualVariance
  ring

end
end NRRGProportionalCutoff
