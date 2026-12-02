import NRRG.Calibration.Feasible.Surplus.RefinedDecomposition

/-! Collection I — Phase III.5F.4D.2A: fixed-surplus amplitude. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

theorem feasibleHarmonic_scaled_capacity {s : ℝ} (hs : s < 1) :
    Tendsto (fun C : ℕ => harmonic C s / (C : ℝ) ^ (1-s))
      atTop (𝓝 (1 / (1-s))) := by
  have hshift := feasibleHarmonic_scaled_succ hs
  apply Metric.tendsto_nhds.2
  intro e he
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hshift e he)
  filter_upwards [eventually_ge_atTop (N+1)] with C hC
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : C ≠ 0)
  simpa only [Nat.cast_succ] using hN n (by omega)

theorem feasibleSurplusTail_scaled (d : ℕ) (s : ℝ) :
    Tendsto (fun C : ℕ => (harmonic (C+d) s - harmonic C s) / (C : ℝ) ^ (-s))
      atTop (𝓝 (d : ℝ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hc : Tendsto (fun C : ℕ => (C : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have hz : Tendsto (fun C : ℕ => ((d : ℝ)+1)/(C : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hc
    have hr : Tendsto (fun C : ℕ => 1 + ((d : ℝ)+1)/(C : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hz
    have hp := hr.rpow_const (p := -s) (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
    rw [Real.one_rpow] at hp
    have hh := ih.add hp
    rw [← Nat.cast_succ] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
    have hc' : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
    have hd : 0 < (C : ℝ)+(d : ℝ)+1 := by positivity
    have hbase : 1 + ((d : ℝ)+1)/(C : ℝ) = ((C : ℝ)+(d : ℝ)+1)/(C : ℝ) := by
      field_simp [hc'.ne']
      ring
    rw [Nat.cast_succ, hbase, Real.div_rpow hd.le hc'.le]
    rw [show C + (d+1) = C+d+1 by omega, feasibleEuler_harmonic_succ]
    push_cast
    ring

theorem feasibleSurplusAmplitude_refined (d : ℕ) {s : ℝ} (hs : s < 1) :
    Tendsto (fun C : ℕ => (C : ℝ) * (harmonic (C+d) s / harmonic C s - 1))
      atTop (𝓝 ((d : ℝ)*(1-s))) := by
  have h := (feasibleSurplusTail_scaled d s).div (feasibleHarmonic_scaled_capacity hs)
    (by positivity : (1 / (1-s) : ℝ) ≠ 0)
  have he : (d : ℝ) / (1 / (1-s)) = (d : ℝ)*(1-s) := by
    rw [div_div_eq_mul_div, div_one]
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hh : 0 < harmonic C s := by
    rw [harmonic_eq_powerSum]
    exact powerSum_pos (by omega) s
  have hp : 0 < (C : ℝ)^(-s) := Real.rpow_pos_of_pos hc _
  change ((harmonic (C+d) s - harmonic C s) / (C : ℝ)^(-s)) /
    (harmonic C s / (C : ℝ)^(1-s)) =
      (C : ℝ) * (harmonic (C+d) s / harmonic C s - 1)
  rw [show 1-s = 1 + (-s) by ring, Real.rpow_add hc, Real.rpow_one]
  field_simp [hc.ne', hh.ne', hp.ne']

end
end NRRGProportionalCutoff
