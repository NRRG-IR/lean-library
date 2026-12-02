import NRRG.Calibration.Feasible.FixedDeficit.Global

/-! Collection I — Phase III.5A: supercapacity amplitude geometry. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

/-- Harmonic amplitude strictly exceeds one above positive capacity. -/
theorem feasibleSupercapacityAmplitude_gt_one {C K : ℕ}
    (hC : 0 < C) (hCK : C < K) (s : ℝ) :
    1 < feasibleFullTotal C K s := by
  rw [feasibleFullTotal_eq, harmonic_eq_powerSum, harmonic_eq_powerSum]
  apply (lt_div_iff₀ (powerSum_pos hC s)).2
  rw [one_mul]
  have he : powerSum K s = powerSum C s +
      ∑ j ∈ Finset.range (K - C), (((C + j : ℕ) : ℝ) + 1) ^ (-s) := by
    conv_lhs => rw [← Nat.add_sub_of_le hCK.le]
    exact Finset.sum_range_add (fun i : ℕ => ((i : ℝ) + 1) ^ (-s)) C (K - C)
  have hp : 0 < ∑ j ∈ Finset.range (K - C),
      (((C + j : ℕ) : ℝ) + 1) ^ (-s) := by
    apply Finset.sum_pos' (fun _ _ => by positivity)
    exact ⟨0, Finset.mem_range.mpr (Nat.sub_pos_of_lt hCK), by positivity⟩
  linarith only [he, hp]

/-- Swapping cutoff and capacity reciprocates the amplitude. -/
theorem feasibleSupercapacityAmplitude_reciprocal {C K : ℕ}
    (hC : 0 < C) (hK : 0 < K) (s : ℝ) :
    feasibleFullTotal C K s = (feasibleFullTotal K C s)⁻¹ := by
  simp only [feasibleFullTotal_eq, harmonic_eq_powerSum]
  field_simp [(powerSum_pos hC s).ne', (powerSum_pos hK s).ne']

/-- Above capacity the amplitude is strictly decreasing in degree. -/
theorem feasibleSupercapacityAmplitude_strictAnti {C K : ℕ}
    (hC : 0 < C) (hCK : C < K) :
    StrictAnti (feasibleFullTotal C K) := by
  intro s t hst
  simp only [feasibleFullTotal_eq, harmonic_eq_powerSum]
  have h := feasibleFullTotal_strictMono hC hCK hst
  simp only [feasibleFullTotal_eq, harmonic_eq_powerSum] at h
  have hc := (div_lt_div_iff₀ (powerSum_pos (hC.trans hCK) s)
    (powerSum_pos (hC.trans hCK) t)).mp h
  apply (div_lt_div_iff₀ (powerSum_pos hC t) (powerSum_pos hC s)).mpr
  linarith only [hc]

/-- A fixed positive surplus has relative cutoff tending to one. -/
theorem fixedSurplusCutoffRatio_tendsto (d : ℕ) :
    Tendsto (fun C : ℕ => ((C + d : ℕ) : ℝ) / (C : ℝ))
      atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add (fixedDeficitRatio_tendsto d)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  have hn : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  rw [Nat.cast_add, add_div, div_self hn]

end
end NRRGProportionalCutoff
