import NRRG.Calibration.Feasible.Surplus.VarianceTransfer

/-! Collection I — IV.11B: unconditional fixed-surplus bias and variance limits. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology BigOperators
noncomputable section

theorem feasibleAP_mean_mass (C K : ℕ) :
    feasibleCalibrationMean C K (ap C) =
      feasibleInclusion C K 2 * feasibleAPTotalMass C K +
      (feasibleInclusion C K 1 - feasibleInclusion C K 2) *
        feasibleAPDiagonalMass C K := by
  classical
  rw [feasible_ap_mean_exact]
  unfold feasibleAPTotalMass feasibleAPDiagonalMass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.1 = p.2
  · have hc : ({p.1,p.2} : Finset (Fin K)).card = 1 := by
      rw [hp]
      simp
    rw [hc, ite_eq_left hp]
    ring
  · have hc : ({p.1,p.2} : Finset (Fin K)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simpa using hp), Finset.card_singleton]
    rw [hc, ite_eq_right hp]
    ring

theorem feasibleAP_mean_surplus_limit (d : ℕ) :
    Tendsto (fun C : ℕ => feasibleCalibrationMean C (C+d) (ap C))
      atTop (𝓝 (1/3 : ℝ)) := by
  have hk : Tendsto (fun C : ℕ => C+d) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with C hC
    omega
  have hr := fixedSurplusCutoffRatio_tendsto d
  have hd := (feasibleHarmonic_one_average_tendsto.comp hk).mul hr
  have hdiag : Tendsto (fun C : ℕ => harmonic (C+d) 1 / (C : ℝ)) atTop (𝓝 0) := by
    rw [zero_mul] at hd
    apply hd.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
    have hn : ((C+d : ℕ) : ℝ) ≠ 0 := by positivity
    change harmonic (C+d) 1 / ((C+d : ℕ) : ℝ) *
      (((C+d : ℕ) : ℝ) / (C : ℝ)) = _
    field_simp [hn]
  have h := ((feasibleSurplusInclusion_two d).mul hr).add
    (((feasibleSurplusInclusion_one d).sub (feasibleSurplusInclusion_two d)).mul hdiag)
  norm_num at h
  apply h.congr
  intro C
  rw [feasibleAP_mean_mass, feasibleAPTotalMass_harmonic, feasibleAPDiagonalMass_harmonic]
  rw [Nat.cast_add]

theorem feasibleFullNRRG_mean_surplus_limit (d : ℕ) {s : ℝ} (hs : s < 1) :
    Tendsto (fun C : ℕ => feasibleCalibrationMean C (C+d) (fullCapacityNRRG C s))
      atTop (𝓝 (1/2 : ℝ)) := by
  have ha : Tendsto (fun C : ℕ => harmonic (C+d) s / harmonic C s) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro e he
    obtain ⟨N,hN⟩ := feasibleSurplusAmplitude_uniform d (le_refl s) hs e he
    filter_upwards [eventually_ge_atTop N] with C hC
    rw [Real.dist_eq]
    exact hN C hC s (le_refl s) (le_refl s)
  have h := (feasibleSurplusInclusion_one d).mul ha
  rw [mul_one] at h
  apply h.congr
  intro C
  rw [feasibleFullNRRG_mean_inclusion, feasibleFullTotal_eq]

theorem feasibleFullResidualBias_surplus_limit (d : ℕ) {s : ℝ} (hs : s < 1) :
    Tendsto (fun C : ℕ => feasibleFullResidualBias C (C+d) s) atTop (𝓝 (1/6 : ℝ)) := by
  have h := (feasibleFullNRRG_mean_surplus_limit d hs).sub (feasibleAP_mean_surplus_limit d)
  norm_num at h
  apply h.congr
  intro C
  rw [feasibleFullResidualBias_eq_means]

theorem feasibleFullResidualVariance_surplus_refined_fixed_pairwise (d : ℕ) {s t : ℝ}
    (hs : s < 1 / 2) (ht : t < 1 / 2) :
    Tendsto (fun C : ℕ => 6*(C : ℝ)*
      (feasibleFullResidualVariance C (C+d) s - feasibleFullResidualVariance C (C+d) t))
      atTop (𝓝 (feasibleRefinedRisk s - feasibleRefinedRisk t)) := by
  apply feasibleFullResidualVariance_surplus_refined_pairwise d hs ht
  have h := (feasibleFullResidualBias_surplus_limit d (show s < 1 by linarith)).add
    (feasibleFullResidualBias_surplus_limit d (show t < 1 by linarith))
  norm_num at h
  exact h

theorem feasibleFullResidualVariance_surplus_refined_zero (d : ℕ) {s : ℝ} (hs : s < 1 / 2) :
    Tendsto (fun C : ℕ => 6*(C : ℝ)*
      (feasibleFullResidualVariance C (C+d) s - feasibleFullResidualVariance C (C+d) 0))
      atTop (𝓝 (feasibleRefinedRisk s)) := by
  have h := feasibleFullResidualVariance_surplus_refined_fixed_pairwise d hs
      (by norm_num : (0 : ℝ) < 1/2)
  have hz : feasibleRefinedRisk 0 = 0 := by norm_num [feasibleRefinedRisk]
  rwa [hz, sub_zero] at h

end
end NRRGProportionalCutoff
