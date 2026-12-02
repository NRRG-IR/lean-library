import NRRG.Calibration.Feasible.Risk.UnifiedMSETransfer

/-! Collection I — Phase III.5D.1: fixed-surplus moving weight limits. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

theorem fixedSurplusShift_tendsto (d : ℕ) :
    Tendsto (fun C : ℕ => C + d) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n] with C hC
  omega

theorem fixedSurplusShiftedPower_tendsto {p : ℕ → ℝ} {tau : ℝ}
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau)) (d : ℕ) :
    Tendsto (fun N : ℕ => p (N - d) / (N : ℝ)) atTop (𝓝 tau) := by
  have hs : Tendsto (fun N : ℕ => N - d) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n + d)] with N hN
    omega
  have h := (hr.comp hs).mul (fixedDeficitCutoffRatio_tendsto d)
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (d + 1)] with N hN
  have hn : ((N - d : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show N - d ≠ 0 by omega)
  change p (N - d) / ((N - d : ℕ) : ℝ) *
    (((N - d : ℕ) : ℝ) / (N : ℝ)) = _
  field_simp [hn]

theorem fixedSurplusAmplitude_tendsto {p : ℕ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau)) (d : ℕ) :
    Tendsto (fun C => feasibleFullTotal C (C + d) (-p C)) atTop
      (𝓝 (Real.exp ((d : ℝ) * tau))) := by
  have h := (fixedDeficitAmplitude_tendsto htau
    (fixedSurplusShiftedPower_tendsto hr d) d).comp (fixedSurplusShift_tendsto d)
  have hi := h.inv₀ (Real.exp_pos _).ne'
  rw [← Real.exp_neg, neg_neg] at hi
  apply hi.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  change (feasibleFullTotal (C + d) (C + d - d) (-p (C + d - d)))⁻¹ = _
  rw [Nat.add_sub_cancel]
  exact (feasibleSupercapacityAmplitude_reciprocal (by omega) (by omega) _).symm

theorem fixedSurplusSquareMass_eq {C K : ℕ} (hC : 0 < C) (hK : 0 < K) (s : ℝ) :
    feasibleFullSquareMass C K s =
      feasibleFullTotal C K s ^ 2 * feasibleFullSquareMass K K s := by
  simp only [feasibleFullSquareMass_eq, feasibleFullTotal_eq, harmonic_eq_powerSum]
  field_simp [(powerSum_pos hC s).ne', (powerSum_pos hK s).ne']

theorem fixedSurplusSquareMass_tendsto {p : ℕ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau)) (d : ℕ) :
    Tendsto (fun C => feasibleFullSquareMass C (C + d) (-p C)) atTop
      (𝓝 (Real.exp ((d : ℝ) * (2 * tau)) *
        ((1 - Real.exp (-tau)) / (1 + Real.exp (-tau))))) := by
  have h := (fixedDeficitSquareMass_tendsto htau
    (fixedSurplusShiftedPower_tendsto hr d) 0).comp (fixedSurplusShift_tendsto d)
  have hv : Tendsto (fun C => feasibleFullSquareMass (C + d) (C + d) (-p C))
      atTop (𝓝 ((1 - Real.exp (-tau)) / (1 + Real.exp (-tau)))) := by
    simpa only [Function.comp_def, Nat.sub_zero, Nat.add_sub_cancel, Nat.cast_zero,
      zero_mul, neg_zero, Real.exp_zero, one_mul] using h
  have ha := (fixedSurplusAmplitude_tendsto htau hr d).pow 2
  have he : Real.exp ((d : ℝ) * tau) ^ 2 = Real.exp ((d : ℝ) * (2 * tau)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hm := ha.mul hv
  rw [he] at hm
  apply hm.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  exact (fixedSurplusSquareMass_eq (by omega) (by omega) _).symm

end
end NRRGProportionalCutoff
