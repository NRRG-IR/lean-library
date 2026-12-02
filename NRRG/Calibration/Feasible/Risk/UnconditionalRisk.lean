import NRRG.Calibration.Feasible.Inclusion.Specialization

/-! Collection I — Phase III.5F.3B.3C: unconditional equal-capacity risk. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

theorem feasibleDegreeRisk_equalCapacity_antagonist_unconditional
    (C : ℕ) (hC : 3 ≤ C) (s : ℝ) :
    feasibleDegreeRisk C C s =
      -(1 / 6 : ℝ) - (1 + 2 * harmonic C 1) / (6 * (C : ℝ)) +
        feasibleAntagonistRisk C s / 6 := by
  obtain ⟨h1, h2, h3⟩ := feasibleInclusion_equalCapacity_three C hC
  exact feasibleDegreeRisk_equalCapacity_antagonist C (by omega) h1 h2 h3 s

theorem feasibleFullMSE_equalCapacity_antagonist_le_unconditional
    (C : ℕ) (hC : 3 ≤ C) (s t : ℝ) :
    feasibleFullMSE C C s ≤ feasibleFullMSE C C t ↔
      feasibleCenteredAntagonistRisk C s ≤ feasibleCenteredAntagonistRisk C t := by
  obtain ⟨h1, h2, h3⟩ := feasibleInclusion_equalCapacity_three C hC
  exact feasibleFullMSE_equalCapacity_antagonist_le C (by omega) h1 h2 h3 s t

theorem feasibleFullMSE_equalCapacity_scaled_difference_unconditional
    (C : ℕ) (hC : 3 ≤ C) (s t : ℝ) :
    6 * (C : ℝ) * (feasibleFullMSE C C s - feasibleFullMSE C C t) =
      feasibleCenteredAntagonistRisk C s - feasibleCenteredAntagonistRisk C t := by
  obtain ⟨h1, h2, h3⟩ := feasibleInclusion_equalCapacity_three C hC
  exact feasibleFullMSE_equalCapacity_scaled_difference C (by omega) h1 h2 h3 s t

theorem feasibleCenteredAntagonistRisk_actual_relative_unconditional
    (C : ℕ) (hC : 3 ≤ C) (s : ℝ) :
    feasibleCenteredAntagonistRisk C s =
      6 * (C : ℝ) * (feasibleFullMSE C C s - feasibleFullMSE C C 0) := by
  obtain ⟨h1, h2, h3⟩ := feasibleInclusion_equalCapacity_three C hC
  exact feasibleCenteredAntagonistRisk_actual_relative C (by omega) h1 h2 h3 s

theorem feasibleFullMSE_refined_relative_tendsto_unconditional
    {s : ℝ} (hs : s < 1 / 2) :
    Tendsto (fun C : ℕ => (C : ℝ) * (feasibleFullMSE C C s - feasibleFullMSE C C 0))
      atTop (𝓝 (feasibleRefinedRisk s / 6)) :=
  feasibleFullMSE_refined_relative_tendsto hs feasibleInclusion_equalCapacity_eventually

theorem feasibleFullMSE_refined_pairwise_tendsto
    {s t : ℝ} (hs : s < 1 / 2) (ht : t < 1 / 2) :
    Tendsto (fun C : ℕ => (C : ℝ) * (feasibleFullMSE C C s - feasibleFullMSE C C t))
      atTop (𝓝 ((feasibleRefinedRisk s - feasibleRefinedRisk t) / 6)) := by
  have h := (feasibleFullMSE_refined_relative_tendsto_unconditional hs).sub
    (feasibleFullMSE_refined_relative_tendsto_unconditional ht)
  convert h using 1
  · funext C
    ring
  · congr 1
    ring

end
end NRRGProportionalCutoff
