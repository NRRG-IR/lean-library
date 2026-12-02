import NRRG.Calibration.Feasible.FixedDeficit.Compactness

/-! Collection I — Phase III.4E.4A: recovery and compact approximate minimizers. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

theorem fixedDeficitRisk_zero (d : ℕ) :
    feasibleFixedDeficitRisk d 0 = 1 / 30 := by
  norm_num [feasibleFixedDeficitRisk, Real.exp_zero]

theorem fixedDeficitInteriorMin_exists (d : ℕ) (hd : 1 ≤ d) :
    ∃ tau : ℝ, 0 < tau ∧ feasibleFixedDeficitRisk d tau < 1 / 30 ∧
      ∀ u : ℝ, 0 ≤ u → feasibleFixedDeficitRisk d tau ≤ feasibleFixedDeficitRisk d u := by
  obtain ⟨t, ht, _⟩ := fixedDeficitEquilibrium_existsUnique hd
  let tau := -Real.log t
  have hp : 0 < tau := neg_pos.mpr (Real.log_neg ht.1.1 ht.1.2)
  have he : Real.exp (-tau) = t := by
    dsimp [tau]
    rw [neg_neg, Real.exp_log ht.1.1]
  have hs : ∀ u : ℝ, 0 ≤ u → u ≠ tau →
      feasibleFixedDeficitRisk d tau < feasibleFixedDeficitRisk d u := by
    intro u hu hne
    rw [fixedDeficitRisk_eq_ratioRisk, fixedDeficitRisk_eq_ratioRisk, he]
    apply fixedDeficitRatioRisk_strict_min hd ht.1 ht.2
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)⟩
    intro h
    have hh := Real.exp_injective (h.trans he.symm)
    exact hne (by linarith)
  refine ⟨tau, hp, ?_, ?_⟩
  · rw [← fixedDeficitRisk_zero d]
    exact hs 0 le_rfl (ne_of_lt hp)
  · intro u hu
    by_cases h : u = tau
    · rw [h]
    · exact (hs u hu h).le

theorem fixedDeficitRecovery_tendsto (d : ℕ) {tau : ℝ} (ht : 0 < tau) :
    Tendsto (fun C : ℕ => feasibleFullMSE C (C - d) (-((C : ℝ) * tau)))
      atTop (𝓝 (feasibleFixedDeficitRisk d tau)) := by
  apply feasibleFixedDeficitRisk_tendsto ht _ d
  apply (tendsto_const_nhds (x := tau)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  have hn : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  change tau = (C : ℝ) * tau / (C : ℝ)
  field_simp

theorem fixedDeficitOptimalRisk_le (C d : ℕ) (s : ℝ) :
    feasibleOptimalRisk C (C - d) ≤ feasibleFullMSE C (C - d) s := by
  have hb : BddBelow (Set.range (feasibleFullMSE C (C - d))) :=
    ⟨0, fun x ⟨u, hu⟩ => by rw [← hu]; exact feasibleFullMSE_nonneg_global C (C - d) u⟩
  exact csInf_le hb ⟨s, rfl⟩

theorem fixedDeficitApproximateMin_compact {d : ℕ} (hd : 1 ≤ d)
    {s : ℕ → ℝ}
    (hs : Tendsto (fun C => feasibleFullMSE C (C - d) (s C) -
      feasibleOptimalRisk C (C - d)) atTop (𝓝 0)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      ∀ᶠ C in atTop, a ≤ -s C / (C : ℝ) ∧ -s C / (C : ℝ) ≤ b := by
  obtain ⟨tau, ht, hg, _⟩ := fixedDeficitInteriorMin_exists d hd
  let r := (feasibleFixedDeficitRisk d tau + 1 / 30) / 2
  have hr : r < 1 / 30 := by dsimp [r]; linarith
  have hlim : feasibleFixedDeficitRisk d tau < r := by dsimp [r]; linarith
  have h := (fixedDeficitRecovery_tendsto d ht).add hs
  rw [add_zero] at h
  have he := h.eventually (gt_mem_nhds hlim)
  apply fixedDeficitPower_compact_of_risk hd hr
  filter_upwards [he] with C hC
  have hb := fixedDeficitOptimalRisk_le C d (-((C : ℝ) * tau))
  change feasibleFullMSE C (C - d) (-((C : ℝ) * tau)) +
    (feasibleFullMSE C (C - d) (s C) - feasibleOptimalRisk C (C - d)) < r at hC
  linarith

end
end NRRGProportionalCutoff
