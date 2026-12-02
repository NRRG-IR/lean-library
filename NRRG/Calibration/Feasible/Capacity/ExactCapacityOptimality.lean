import NRRG.Calibration.Feasible.Boundary.Floor

/-! Collection I — Phase III.2: global exact-capacity optimality. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- At positive exact capacity the harmonic amplitude is identically one. -/
theorem feasibleFullTotal_exact_capacity {C : ℕ} (hC : 0 < C) (s : ℝ) :
    feasibleFullTotal C C s = 1 := by
  rw [feasibleFullTotal_eq, harmonic_eq_powerSum]
  exact div_self (powerSum_pos hC s).ne'

/-- The exact-capacity proxy floor is independent of reciprocal degree. -/
def feasibleExactCapacityFiniteFloor (C : ℕ) : ℝ :=
  hitMoment C 2 - 2 * hitMoment C 3 + hitMoment C 4

theorem feasibleFullProxyMSE_ge_exact_capacity_floor {C : ℕ}
    (hC : 1 < C) (s : ℝ) :
    feasibleExactCapacityFiniteFloor C ≤ feasibleFullProxyMSE C C s := by
  have hc : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  rw [feasibleFullProxyMSE_subcapacity_closed hC le_rfl,
    feasibleFullTotal_exact_capacity (show 0 < C by omega), div_self hc]
  have hv := feasibleFullCorrection_nonneg (C := C) hC s
  have hm : hitMoment C 2 ≤ hitMoment C 1 := hitMoment_antitone C (by decide)
  have hn := mul_nonneg (sub_nonneg.mpr hm) hv
  unfold feasibleExactCapacityFiniteFloor
  nlinarith only [hn]

theorem feasibleExactCapacityFiniteFloor_tendsto :
    Tendsto feasibleExactCapacityFiniteFloor atTop (𝓝 (1 / 30 : ℝ)) := by
  obtain ⟨_, h2, h3, h4⟩ := hitMoment_limits
  have h := (h2.sub (h3.const_mul 2)).add h4
  unfold feasibleExactCapacityFiniteFloor
  convert h using 1
  norm_num

/-- Uniform actual-risk lower bound at exact capacity. -/
theorem feasibleFullMSE_eventually_ge_exact_capacity_floor {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ C in atTop, ∀ s : ℝ, 1 / 30 - ε ≤ feasibleFullMSE C C s := by
  let L : ℝ := 1 / 30
  have hL : 0 ≤ L := by norm_num [L]
  let η : ℝ := ε / (2 * (L + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  have heq : η * (L + 1) = ε / 2 := by
    dsimp [η]
    field_simp [show L + 1 ≠ 0 by linarith]
  have hηL : η * L ≤ ε / 2 := by nlinarith only [heq, hη]
  have hgap : L - ε < L / (1 + η) := by
    apply (lt_div_iff₀ (show 0 < 1 + η by positivity)).mpr
    have hp : 0 ≤ ε * η := mul_nonneg hε.le hη.le
    calc
      (L - ε) * (1 + η) = L + η * L - ε - ε * η := by ring
      _ ≤ L + ε / 2 - ε - ε * η :=
        sub_le_sub_right (sub_le_sub_right (by
          simpa only [add_comm] using add_le_add_left hηL L) ε) (ε * η)
      _ ≤ L + ε / 2 - ε := sub_le_self _ hp
      _ = L - ε / 2 := by ring
      _ < L := sub_lt_self _ (by positivity)
  have hr : Tendsto (fun C : ℕ => (C : ℝ) / (C : ℝ)) atTop (𝓝 1) := by
    apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hc
    exact (div_self (by exact_mod_cast (show C ≠ 0 by omega) : (C : ℝ) ≠ 0)).symm
  have hK : Tendsto (id : ℕ → ℕ) atTop atTop := tendsto_id
  have hb := apErrorBound_tendsto_zero hK hr
  have hf := feasibleExactCapacityFiniteFloor_tendsto
  have ht : Tendsto (fun C => (feasibleExactCapacityFiniteFloor C -
      (1 + η⁻¹) * apErrorBound C C) / (1 + η)) atTop (𝓝 (L / (1 + η))) := by
    simpa only [mul_zero, sub_zero, L, id_eq] using
      (hf.sub (hb.const_mul (1 + η⁻¹))).div_const (1 + η)
  filter_upwards [ht.eventually (lt_mem_nhds hgap),
    eventually_ge_atTop (2 : ℕ)] with C hl hc
  intro s
  have hk : 1 < C := hc
  have hp := feasibleFullProxyMSE_ge_exact_capacity_floor hk s
  have hs := (feasibleFullMSE_proxy_sandwich (show 0 < C by omega) hk le_rfl s η hη).2
  have hh := (lt_div_iff₀ (show 0 < 1 + η by positivity)).mp hl
  change L - ε ≤ feasibleFullMSE C C s
  have hbound : feasibleExactCapacityFiniteFloor C -
      (1 + η⁻¹) * apErrorBound C C ≤
      (1 + η) * feasibleFullMSE C C s := by
    apply (sub_le_iff_le_add).2
    exact hp.trans hs
  have hstrict : (L - ε) * (1 + η) <
      (1 + η) * feasibleFullMSE C C s := hh.trans_le hbound
  apply le_of_not_gt
  intro hbad
  have hbad' := mul_lt_mul_of_pos_left hbad (show 0 < 1 + η by positivity)
  rw [mul_comm (L - ε) (1 + η)] at hstrict
  exact (not_lt_of_ge hbad'.le) hstrict

/-- Arbitrary moving degrees obey the stronger exact-capacity floor. -/
theorem feasibleFullMSE_exact_capacity_moving_floor (s : ℕ → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ C in atTop, 1 / 30 - ε ≤ feasibleFullMSE C C (s C) := by
  filter_upwards [feasibleFullMSE_eventually_ge_exact_capacity_floor hε] with C hc
  exact hc (s C)

/-- The finite global infima converge to the exact-capacity optimum. -/
theorem feasibleOptimalRisk_exact_capacity_tendsto :
    Tendsto (fun C : ℕ => feasibleOptimalRisk C C) atTop (𝓝 (1 / 30 : ℝ)) := by
  have hz := feasibleFullMSE_exact_capacity_limit 0
  rw [(feasibleExactCapacityRisk_eq_floor_iff 0).mpr (by norm_num)] at hz
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hl := feasibleFullMSE_eventually_ge_exact_capacity_floor (show 0 < ε / 2 by positivity)
  have hu := Metric.tendsto_nhds.1 hz ε hε
  filter_upwards [hl, hu] with C hl hu
  have hb : BddBelow (Set.range (feasibleFullMSE C C)) :=
    ⟨0, fun x ⟨s, hs⟩ => by rw [← hs]; exact feasibleFullMSE_nonneg_global C C s⟩
  have hlo : 1 / 30 - ε / 2 ≤ feasibleOptimalRisk C C :=
    le_csInf ⟨_, ⟨0, rfl⟩⟩ (fun x ⟨s, hs⟩ => by rw [← hs]; exact hl s)
  have hhi : feasibleOptimalRisk C C ≤ feasibleFullMSE C C 0 :=
    csInf_le hb ⟨_, rfl⟩
  rw [Real.dist_eq] at hu ⊢
  have hh := (abs_lt.mp hu).2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end
end NRRGProportionalCutoff
