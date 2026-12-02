import NRRG.Calibration.Feasible.Risk.ProxyRisk

/-! Proportional limits of the full-capacity subcapacity proxy risk. -/
open Filter
open scoped BigOperators Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Limiting harmonic amplitude under full-capacity normalization. -/
def feasibleLimitTotal (κ s : ℝ) : ℝ :=
  if s < 1 then κ ^ (1 - s) else 1

/-- Limiting squared harmonic mass. -/
def feasibleLimitSquareMass (s : ℝ) : ℝ :=
  if s ≤ 1 then 0 else realZeta (2 * s) / realZeta s ^ 2

/-- Completed-square subcapacity limiting risk. -/
def feasibleSubcapacityRisk (κ s : ℝ) : ℝ :=
  κ ^ 2 / 80 + (feasibleLimitTotal κ s - 3 * κ / 4)^2 / 3 +
    feasibleLimitSquareMass s / 6

theorem feasibleFullSquareMass_eq (C K : ℕ) (s : ℝ) :
    feasibleFullSquareMass C K s = harmonic K (2 * s) / harmonic C s ^ 2 := by
  unfold feasibleFullSquareMass feasibleScoreWeight harmonic
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  unfold rank
  have hr : 0 < (r.val : ℝ) + 1 := by positivity
  have he : (-s) + (-s) = -(2 * s) := by ring
  have hp :
      ((r.val : ℝ) + 1) ^ (-s) * ((r.val : ℝ) + 1) ^ (-s) =
        ((r.val : ℝ) + 1) ^ (-(2 * s)) := by
    rw [← Real.rpow_add hr, he]
  rw [← hp, ← inv_pow]
  ring

theorem feasibleFullCorrection_limit {K : ℕ → ℕ} {s : ℕ → ℝ} {a v : ℝ}
    (hK : Tendsto K atTop atTop)
    (ha : Tendsto (fun C => feasibleFullTotal C (K C) (s C)) atTop (𝓝 a))
    (hv : Tendsto (fun C => feasibleFullSquareMass C (K C) (s C)) atTop (𝓝 v)) :
    Tendsto (fun C => feasibleFullCorrection C (K C) (s C)) atTop (𝓝 v) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hK
  have hsub : Tendsto (fun C => (K C : ℝ) - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [tendsto_atTop.1 ht (x + 1)] with C hC
    exact le_sub_iff_add_le.mpr hC
  have hfac := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsub).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [zero_add] at hfac
  have hfac' : Tendsto (fun C => (K C : ℝ) / ((K C : ℝ) - 1)) atTop (𝓝 1) := by
    apply hfac.congr'
    filter_upwards [hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hk
    have hk' : (1 : ℝ) < K C := by exact_mod_cast (show 1 < K C by omega)
    change 1 / ((K C : ℝ) - 1) + 1 = _
    field_simp [(sub_pos.mpr hk').ne']
    ring
  simpa only [sub_zero, one_mul, feasibleFullCorrection, Function.comp_apply] using
    hfac'.mul (hv.sub ((ha.pow 2).div_atTop ht))

/-- Transfer arbitrary moving-degree weight limits to the subcapacity proxy risk. -/
theorem feasibleFullProxyMSE_tendsto_of_weight_limits
    {K : ℕ → ℕ} {s : ℕ → ℝ} {b a v : ℝ}
    (hK : Tendsto K atTop atTop) (hKC : ∀ᶠ C in atTop, K C ≤ C)
    (hb : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 b))
    (ha : Tendsto (fun C => feasibleFullTotal C (K C) (s C)) atTop (𝓝 a))
    (hv : Tendsto (fun C => feasibleFullCorrection C (K C) (s C)) atTop (𝓝 v)) :
    Tendsto (fun C => feasibleFullProxyMSE C (K C) (s C)) atTop
      (𝓝 (b^2 / 80 + (a - 3 * b / 4)^2 / 3 + v / 6)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hitMoment_limits
  have h := ((((ha.pow 2).mul (h2.comp hK)).sub
    (((ha.const_mul 2).mul hb).mul (h3.comp hK))).add
    ((hb.pow 2).mul (h4.comp hK))).add
    (((h1.comp hK).sub (h2.comp hK)).mul hv)
  have he : a^2 * (1 / 3) - 2 * a * b * (1 / 4) + b^2 * (1 / 5) +
      (1 / 2 - 1 / 3) * v = b^2 / 80 + (a - 3 * b / 4)^2 / 3 + v / 6 := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [hK.eventually (eventually_ge_atTop (2 : ℕ)), hKC] with C hk hc
  exact (feasibleFullProxyMSE_subcapacity_closed (show 1 < K C by omega) hc (s C)).symm

/-- Fixed-degree proportional proxy-risk convergence, including negative degrees. -/
theorem feasibleFullProxyMSE_fixed_limit {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleFullProxyMSE C (K C) s) atTop
      (𝓝 (feasibleSubcapacityRisk κ s)) := by
  have hK := (feasible_cutoff_ratios hκ hr).2.2.1
  have hKC : ∀ᶠ C in atTop, K C ≤ C := by
    filter_upwards [hr.eventually (gt_mem_nhds hκ1), eventually_ge_atTop (1 : ℕ)] with C hc hp
    have hp' : (0 : ℝ) < C := by exact_mod_cast hp
    have hh : (K C : ℝ) < C := by
      have hh := (div_lt_iff₀ hp').mp hc
      simpa only [one_mul] using hh
    exact_mod_cast hh.le
  have ha : Tendsto (fun C => feasibleFullTotal C (K C) s) atTop
      (𝓝 (feasibleLimitTotal κ s)) := by
    simpa only [feasibleFullTotal_eq, feasibleLimitTotal] using
      (feasible_harmonic_ratio_limit (s := s) hκ hr)
  have hv : Tendsto (fun C => feasibleFullSquareMass C (K C) s) atTop
      (𝓝 (feasibleLimitSquareMass s)) := by
    simpa only [feasibleFullSquareMass_eq, feasibleLimitSquareMass] using
      (feasible_harmonic_squareMass_limit (s := s) hκ hr)
  exact feasibleFullProxyMSE_tendsto_of_weight_limits hK hKC hr ha
    (feasibleFullCorrection_limit hK ha hv)

end
end NRRGProportionalCutoff
