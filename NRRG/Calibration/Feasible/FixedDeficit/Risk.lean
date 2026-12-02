import NRRG.Calibration.Feasible.FixedDeficit.Normalization

/-! Collection I — Phase III.4D: fixed-deficit weight and risk limits. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- A fixed deficit has asymptotically full relative cutoff. -/
theorem fixedDeficitCutoffRatio_tendsto (d : ℕ) :
    Tendsto (fun C : ℕ => (↑(C - d) : ℝ) / (C : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (fixedDeficitRatio_tendsto d)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (max d 1)] with C hc
  have hd : d ≤ C := le_trans (le_max_left _ _) hc
  have hC : 1 ≤ C := le_trans (le_max_right _ _) hc
  have hn : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  rw [Nat.cast_sub hd]
  field_simp

/-- Fixed-deficit retained harmonic amplitude. -/
theorem fixedDeficitAmplitude_tendsto {p : ℕ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau))
    (d : ℕ) :
    Tendsto (fun C => feasibleFullTotal C (C - d) (-p C)) atTop
      (𝓝 (Real.exp (-((d : ℝ) * tau)))) := by
  have hq := (fixedDeficitGeometricRatio_bounds htau).2
  have hn : 1 - Real.exp (-tau) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq)
  have hi : (1 - Real.exp (-tau))⁻¹ ≠ 0 := inv_ne_zero hn
  have h := (fixedDeficitNormalization_tendsto htau hr d).div
    (fixedDeficitFullNormalization_tendsto htau hr) hi
  rw [mul_div_cancel_right₀ _ hi] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hc
  have hz : (C : ℝ) ^ p C ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast
      (show 0 < C by omega)) _)
  rw [feasibleFullTotal_eq]
  change (harmonic (C - d) (-p C) / (C : ℝ) ^ p C) /
    (harmonic C (-p C) / (C : ℝ) ^ p C) =
    harmonic (C - d) (-p C) / harmonic C (-p C)
  by_cases hh : harmonic C (-p C) = 0
  · simp [hh]
  · field_simp [hz, hh]

/-- Doubling the moving power doubles its normalized limit. -/
theorem fixedDeficitDoublePower_tendsto {p : ℕ → ℝ} {tau : ℝ}
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau)) :
    Tendsto (fun C : ℕ => (2 * p C) / (C : ℝ)) atTop (𝓝 (2 * tau)) := by
  simpa only [mul_div_assoc] using hr.const_mul (2 : ℝ)

/-- Exact simplification of the limiting squared-mass ratio. -/
theorem fixedDeficitSquareRatio_eq {tau : ℝ} (htau : 0 < tau) (d : ℕ) :
    (Real.exp (-((d : ℝ) * (2 * tau))) * (1 - Real.exp (-(2 * tau)))⁻¹) /
      ((1 - Real.exp (-tau))⁻¹)^2 =
    Real.exp (-((d : ℝ) * (2 * tau))) *
      ((1 - Real.exp (-tau)) / (1 + Real.exp (-tau))) := by
  have hq := fixedDeficitGeometricRatio_bounds htau
  have he : Real.exp (-(2 * tau)) = Real.exp (-tau) ^ 2 := by
    rw [show -(2 * tau) = -tau + -tau by ring, Real.exp_add, pow_two]
  rw [he]
  have h1 : 1 - Real.exp (-tau) ≠ 0 := by linarith [hq.2]
  have h2 : 1 + Real.exp (-tau) ≠ 0 := by linarith [hq.1]
  have h3 : 1 - Real.exp (-tau)^2 ≠ 0 := by
    rw [show 1 - Real.exp (-tau)^2 = (1 - Real.exp (-tau)) * (1 + Real.exp (-tau)) by ring]
    exact mul_ne_zero h1 h2
  field_simp [h1, h2, h3]
  ring

/-- Fixed-deficit squared mass has a nonvanishing geometric limit. -/
theorem fixedDeficitSquareMass_tendsto {p : ℕ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau))
    (d : ℕ) :
    Tendsto (fun C => feasibleFullSquareMass C (C - d) (-p C)) atTop
      (𝓝 (Real.exp (-((d : ℝ) * (2 * tau))) *
        ((1 - Real.exp (-tau)) / (1 + Real.exp (-tau))))) := by
  have hq := (fixedDeficitGeometricRatio_bounds htau).2
  have hi : (1 - Real.exp (-tau))⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (ne_of_gt hq))
  have h := (fixedDeficitNormalization_tendsto (show 0 < 2 * tau by linarith)
    (fixedDeficitDoublePower_tendsto hr) d).div
    ((fixedDeficitFullNormalization_tendsto htau hr).pow 2) (pow_ne_zero 2 hi)
  rw [fixedDeficitSquareRatio_eq htau d] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hc
  have hC : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hz : (C : ℝ) ^ p C ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hC _)
  have he : (C : ℝ) ^ (2 * p C) = ((C : ℝ) ^ p C)^2 := by
    rw [show 2 * p C = p C + p C by ring, Real.rpow_add hC, pow_two]
  rw [feasibleFullSquareMass_eq]
  change (harmonic (C - d) (-(2 * p C)) / (C : ℝ) ^ (2 * p C)) /
    (harmonic C (-p C) / (C : ℝ) ^ p C)^2 =
    harmonic (C - d) (2 * -p C) / harmonic C (-p C)^2
  rw [he, show -(2 * p C) = 2 * -p C by ring, div_pow]
  by_cases hh : harmonic C (-p C) = 0
  · simp [hh]
  · field_simp [hz, hh]

/-- Limiting fixed-deficit AP approximation risk. -/
def feasibleFixedDeficitRisk (d : ℕ) (tau : ℝ) : ℝ :=
  1 / 80 + (Real.exp (-((d : ℝ) * tau)) - 3 / 4)^2 / 3 +
    (Real.exp (-((d : ℝ) * (2 * tau))) *
      ((1 - Real.exp (-tau)) / (1 + Real.exp (-tau)))) / 6

/-- Actual NRRG MSE converges to the fixed-deficit risk. -/
theorem feasibleFixedDeficitRisk_tendsto {p : ℕ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau))
    (d : ℕ) :
    Tendsto (fun C => feasibleFullMSE C (C - d) (-p C)) atTop
      (𝓝 (feasibleFixedDeficitRisk d tau)) := by
  have hq := fixedDeficitGeometricRatio_bounds htau
  have hv : 0 ≤ Real.exp (-((d : ℝ) * (2 * tau))) *
      ((1 - Real.exp (-tau)) / (1 + Real.exp (-tau))) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (by linarith [hq.2]) (by linarith [hq.1]))
  exact feasibleFullMSE_boundary_of_weight_limits
    (Eventually.of_forall fun C => Nat.sub_le C d)
    (fixedDeficitCutoffRatio_tendsto d)
    (fixedDeficitAmplitude_tendsto htau hr d)
    (fixedDeficitSquareMass_tendsto htau hr d) hv

end
end NRRGProportionalCutoff
