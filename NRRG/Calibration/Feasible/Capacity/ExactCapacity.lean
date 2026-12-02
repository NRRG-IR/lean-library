import NRRG.Calibration.Feasible.Risk.GlobalConsistency

/-! Collection I — Phase II.7: exact-capacity limiting degeneracy. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- At the capacity boundary the limiting amplitude is independent of degree. -/
theorem feasibleLimitTotal_one (s : ℝ) : feasibleLimitTotal 1 s = 1 := by
  unfold feasibleLimitTotal
  split_ifs <;> simp

/-- The exact-capacity limiting risk. -/
def feasibleExactCapacityRisk (s : ℝ) : ℝ :=
  1 / 30 + feasibleLimitSquareMass s / 6

theorem feasibleSubcapacityRisk_one (s : ℝ) :
    feasibleSubcapacityRisk 1 s = feasibleExactCapacityRisk s := by
  unfold feasibleSubcapacityRisk feasibleExactCapacityRisk
  rw [feasibleLimitTotal_one]
  ring

theorem feasibleExactCapacityRisk_lower_bound (s : ℝ) :
    1 / 30 ≤ feasibleExactCapacityRisk s := by
  unfold feasibleExactCapacityRisk
  have h := feasibleLimitSquareMass_nonneg s
  linarith

theorem feasibleExactCapacityRisk_eq_floor_iff (s : ℝ) :
    feasibleExactCapacityRisk s = 1 / 30 ↔ s ≤ 1 := by
  unfold feasibleExactCapacityRisk feasibleLimitSquareMass
  split_ifs with hs
  · simp [hs]
  · have h : 1 < s := lt_of_not_ge hs
    have hp : 0 < realZeta (2 * s) / realZeta s ^ 2 :=
      div_pos (realZeta_pos (by linarith)) (sq_pos_of_pos (realZeta_pos h))
    constructor
    · intro he
      exfalso
      linarith
    · intro he
      exact (hs he).elim

/-- Fixed-degree convergence at the capacity boundary, from feasible cutoffs. -/
theorem feasibleFullMSE_capacity_limit {K : ℕ → ℕ} {s : ℝ}
    (hKC : ∀ᶠ C in atTop, K C ≤ C)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun C => feasibleFullMSE C (K C) s) atTop
      (𝓝 (feasibleExactCapacityRisk s)) := by
  have hK := (feasible_cutoff_ratios (by norm_num : (0 : ℝ) < 1) hr).2.2.1
  have ha : Tendsto (fun C => feasibleFullTotal C (K C) s) atTop
      (𝓝 (feasibleLimitTotal 1 s)) := by
    simpa only [feasibleFullTotal_eq, feasibleLimitTotal] using
      (feasible_harmonic_ratio_limit (s := s) (by norm_num : (0 : ℝ) < 1) hr)
  have hv : Tendsto (fun C => feasibleFullSquareMass C (K C) s) atTop
      (𝓝 (feasibleLimitSquareMass s)) := by
    simpa only [feasibleFullSquareMass_eq, feasibleLimitSquareMass] using
      (feasible_harmonic_squareMass_limit (s := s) (by norm_num : (0 : ℝ) < 1) hr)
  have hp : Tendsto (fun C => feasibleFullProxyMSE C (K C) s) atTop
      (𝓝 (feasibleSubcapacityRisk 1 s)) :=
    feasibleFullProxyMSE_tendsto_of_weight_limits hK hKC hr ha
      (feasibleFullCorrection_limit hK ha hv)
  rw [feasibleSubcapacityRisk_one] at hp
  exact feasibleFullMSE_tendsto_of_proxy (s := fun _ => s) hK hKC hr
    (le_trans (by norm_num) (feasibleExactCapacityRisk_lower_bound s)) hp

/-- Exact equality of cutoff and capacity is a special case. -/
theorem feasibleFullMSE_exact_capacity_limit (s : ℝ) :
    Tendsto (fun C : ℕ => feasibleFullMSE C C s) atTop
      (𝓝 (feasibleExactCapacityRisk s)) := by
  have hr : Tendsto (fun C : ℕ => (C : ℝ) / (C : ℝ)) atTop (𝓝 1) := by
    apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hc
    exact (div_self (by exact_mod_cast (show C ≠ 0 by omega) : (C : ℝ) ≠ 0)).symm
  exact feasibleFullMSE_capacity_limit (K := id) (Filter.Eventually.of_forall fun _ => le_rfl) hr

/-- Canonical subcapacity degrees escape to negative infinity at the boundary. -/
theorem feasibleCanonicalDegree_tendsto_atBot {κ : ℕ → ℝ}
    (hk : Tendsto κ atTop (𝓝 1))
    (hf : ∀ᶠ n in atTop, 0 < κ n ∧ κ n < 1) :
    Tendsto (fun n => feasibleCanonicalDegree (κ n)) atTop atBot := by
  have hl : Tendsto (fun n => Real.log (κ n)) atTop (𝓝 0) := by
    have hcomp : Tendsto (Real.log ∘ κ) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hk
    rw [Real.log_one] at hcomp
    change Tendsto (Real.log ∘ κ) atTop (𝓝 0)
    exact hcomp
  apply tendsto_atBot.2
  intro M
  have hc : 0 < -Real.log (3 / 4 : ℝ) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hm : Tendsto (fun n => M * Real.log (κ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hl.const_mul M
  filter_upwards [hf, hm.eventually (gt_mem_nhds hc)] with n hn hb
  have hi := feasibleCanonicalDegree_log_identity hn.1 hn.2
  have hlog := Real.log_neg hn.1 hn.2
  by_contra! h
  have hh := mul_le_mul_of_nonpos_right h.le hlog.le
  linarith

end
end NRRGProportionalCutoff
