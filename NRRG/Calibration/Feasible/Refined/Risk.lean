import NRRG.Calibration.Feasible.Harmonic.NegativeHarmonic

/-! Collection I — Phase III.5F.3C.3: refined actual-risk convergence. -/
namespace NRRGProportionalCutoff
open Filter
open scoped BigOperators Topology
noncomputable section

def feasibleRefinedRisk (s : ℝ) : ℝ :=
  (1 - s)^2 / (1 - 2*s) - 1 / (1 - s)

theorem feasibleRefinedRisk_eq (s : ℝ) (hs : s < 1 / 2) :
    feasibleRefinedRisk s = s^2 / (1 - 2*s) - s / (1 - s) := by
  unfold feasibleRefinedRisk
  have h1 : 1 - s ≠ 0 := by linarith
  have h2 : 1 - 2*s ≠ 0 := by linarith
  have ha : (1 - s)^2 / (1 - 2*s) = 1 + s^2 / (1 - 2*s) := by
    apply (div_eq_iff h2).2
    rw [add_mul, one_mul, div_mul_cancel₀ _ h2]
    ring
  have hb : 1 / (1 - s) = 1 + s / (1 - s) := by
    apply (div_eq_iff h1).2
    rw [add_mul, one_mul, div_mul_cancel₀ _ h1]
    ring
  rw [ha, hb]
  ring

theorem feasibleScaledConcentration_tendsto {s : ℝ} (hs : s < 1 / 2) :
    Tendsto (fun C : ℕ => (C : ℝ) * (harmonic C (2*s) / harmonic C s ^ 2))
      atTop (𝓝 ((1-s)^2 / (1-2*s))) := by
  have h1 : 1-s ≠ 0 := by linarith
  have h2 : 1-2*s ≠ 0 := by linarith
  have ha := feasibleHarmonic_scaled_succ (s := s) (by linarith)
  have hb := feasibleHarmonic_scaled_succ (s := 2*s) (by linarith)
  have ht := hb.div (ha.pow 2) (pow_ne_zero 2 (div_ne_zero one_ne_zero h1))
  have hl : (1 / (1-2*s)) / (1 / (1-s))^2 = (1-s)^2 / (1-2*s) := by
    field_simp [h1, h2]
  rw [hl] at ht
  have hshift : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ) *
      (harmonic (n+1) (2*s) / harmonic (n+1) s ^ 2)) atTop
      (𝓝 ((1-s)^2 / (1-2*s))) := by
    apply ht.congr'
    filter_upwards with n
    have hp : 0 < (n : ℝ)+1 := by positivity
    have hh : harmonic (n+1) s ≠ 0 := by
      rw [harmonic_eq_powerSum]
      exact ne_of_gt (powerSum_pos (by omega) s)
    have hpow : (((n : ℝ)+1) ^ (1-s))^2 =
        ((n : ℝ)+1) ^ (1-2*s) * ((n : ℝ)+1) := by
      calc
        _ = ((n : ℝ)+1) ^ ((1-s)+(1-s)) := by rw [pow_two, Real.rpow_add hp]
        _ = ((n : ℝ)+1) ^ ((1-2*s)+1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hp, Real.rpow_one]
    change (harmonic (n+1) (2*s) / ((n : ℝ)+1) ^ (1-2*s)) /
      (harmonic (n+1) s / ((n : ℝ)+1) ^ (1-s))^2 =
      ((n+1 : ℕ) : ℝ) * (harmonic (n+1) (2*s) / harmonic (n+1) s ^ 2)
    push_cast
    field_simp [hh, ne_of_gt (Real.rpow_pos_of_pos hp (1-s)),
      ne_of_gt (Real.rpow_pos_of_pos hp (1-2*s))]
    rw [hpow]
    ring
  apply Metric.tendsto_nhds.2
  intro e he
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hshift e he)
  filter_upwards [eventually_ge_atTop (N+1)] with C hC
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : C ≠ 0)
  exact hN n (by omega)

theorem feasibleCenteredAntagonistRisk_tendsto {s : ℝ} (hs : s < 1 / 2) :
    Tendsto (fun C : ℕ => feasibleCenteredAntagonistRisk C s)
      atTop (𝓝 (feasibleRefinedRisk s)) := by
  have h := (feasibleScaledConcentration_tendsto hs).sub
    (feasibleHarmonicCompensation_tendsto (s := s) (by linarith))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  exact (feasibleCenteredAntagonistRisk_reflected C (by omega) s).symm

theorem feasibleFullMSE_refined_relative_tendsto {s : ℝ} (hs : s < 1 / 2)
    (hi : ∀ᶠ C : ℕ in atTop, feasibleInclusion C C 1 = 1 / 2 ∧
      feasibleInclusion C C 2 = 1 / 3 ∧ feasibleInclusion C C 3 = 1 / 4) :
    Tendsto (fun C : ℕ => (C : ℝ) * (feasibleFullMSE C C s - feasibleFullMSE C C 0))
      atTop (𝓝 (feasibleRefinedRisk s / 6)) := by
  have h := (feasibleCenteredAntagonistRisk_tendsto hs).div_const 6
  apply h.congr'
  filter_upwards [hi, eventually_ge_atTop (1 : ℕ)] with C hC hp
  rw [feasibleCenteredAntagonistRisk_actual_relative C (by omega) hC.1 hC.2.1 hC.2.2 s]
  ring

end
end NRRGProportionalCutoff
