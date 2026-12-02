import NRRG.Calibration.Feasible.Boundary.Logarithm

/-! Collection I — Phase III.3C: growing-deficit global optimality. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- Canonical degree for a growing sublinear deficit. -/
def feasibleGrowingDegree (C K : ℕ) : ℝ :=
  -((C : ℝ) * Real.log (4 / 3) / ((C : ℝ) - K))

/-- Boundary risk for a moving positive power at a prescribed deficit scale. -/
theorem feasibleGrowingRisk_tendsto {K : ℕ → ℕ} {p : ℕ → ℝ} {lam : ℝ}
    (hKC : ∀ᶠ C in atTop, K C ≤ C)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 1))
    (hp : ∀ᶠ C in atTop, 0 < p C)
    (hs : Tendsto (fun C : ℕ => (p C + 1) / (C : ℝ)) atTop (𝓝 0))
    (hl : Tendsto (fun C => p C * (1 - (K C : ℝ) / C)) atTop (𝓝 lam)) :
    Tendsto (fun C => feasibleFullMSE C (K C) (-p C)) atTop
      (𝓝 (1 / 80 + (Real.exp (-lam) - 3 / 4)^2 / 3)) := by
  have hK := (feasible_cutoff_ratios (by norm_num : (0 : ℝ) < 1) hr).2.2.1
  have hk : ∀ᶠ C in atTop, 0 < K C := hK.eventually (eventually_ge_atTop 1)
  have hx : Tendsto (fun C => 1 - (K C : ℝ) / C) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
    rw [sub_self] at h
    exact h
  have hsk : Tendsto (fun C => (p C + 1) / (K C : ℝ)) atTop (𝓝 0) := by
    have h := hs.div hr (by norm_num : (1 : ℝ) ≠ 0)
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [hk, eventually_ge_atTop (1 : ℕ)] with C hk hc
    have hk' : (K C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
    have hc' : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
    change ((p C + 1) / (C : ℝ)) / ((K C : ℝ) / C) = _
    field_simp
  have hpow := boundaryRatioPower_tendsto hx (hp.mono fun _ h => h.le) hl
  have hpow' : Tendsto (fun C => ((K C : ℝ) / C) ^ (p C + 1)) atTop
      (𝓝 (Real.exp (-lam))) := by
    apply hpow.congr'
    filter_upwards with C
    rw [sub_sub_cancel]
  have ha := movingAmplitude_tendsto_of_ratio_power hk hp hs hsk hpow'
  have hv := movingSquareMass_tendsto_zero hKC hp hs
  have h := feasibleFullMSE_boundary_of_weight_limits hKC hr ha hv (by norm_num)
  simpa only [zero_div, add_zero] using h

/-- The canonical moving degree attains the universal boundary floor. -/
theorem feasibleGrowingCanonicalRisk_tendsto {K : ℕ → ℕ}
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 1))
    (hd : Tendsto (fun C : ℕ => (C : ℝ) - K C) atTop atTop) :
    Tendsto (fun C => feasibleFullMSE C (K C) (feasibleGrowingDegree C (K C)))
      atTop (𝓝 (1 / 80)) := by
  let L : ℝ := Real.log (4 / 3)
  let p : ℕ → ℝ := fun C => (C : ℝ) * L / ((C : ℝ) - K C)
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hdpos := hd.eventually (eventually_ge_atTop (1 : ℝ))
  have hC := eventually_ge_atTop (1 : ℕ)
  have hKC : ∀ᶠ C in atTop, K C ≤ C := by
    filter_upwards [hdpos] with C h
    exact_mod_cast (show (K C : ℝ) ≤ C by linarith)
  have hp : ∀ᶠ C in atTop, 0 < p C := by
    filter_upwards [hdpos, hC] with C hd hc
    have hc' : (0 : ℝ) < C := by exact_mod_cast hc
    exact div_pos (mul_pos hc' hL) (by linarith)
  have hi := tendsto_inv_atTop_zero.comp hd
  have hj := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs : Tendsto (fun C : ℕ => (p C + 1) / (C : ℝ)) atTop (𝓝 0) := by
    have h := (hi.const_mul L).add hj
    simp only [mul_zero, zero_add] at h
    apply h.congr'
    filter_upwards [hdpos, hC] with C hd hc
    have hc' : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
    have hd' : (C : ℝ) - K C ≠ 0 := by linarith
    change L * ((C : ℝ) - K C)⁻¹ + (C : ℝ)⁻¹ = (p C + 1) / C
    dsimp [p]
    field_simp
  have hl : Tendsto (fun C => p C * (1 - (K C : ℝ) / C)) atTop (𝓝 L) := by
    apply (tendsto_const_nhds (x := L)).congr'
    filter_upwards [hdpos, hC] with C hd hc
    have hc' : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
    have hd' : (C : ℝ) - K C ≠ 0 := by linarith
    change L = p C * (1 - (K C : ℝ) / C)
    dsimp [p]
    field_simp
  have h := feasibleGrowingRisk_tendsto hKC hr hp hs hl
  have he : Real.exp (-L) = 3 / 4 := by
    dsimp [L]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
    norm_num
  rw [he] at h
  norm_num at h
  exact h

/-- Global finite infima converge to the growing-deficit floor. -/
theorem feasibleGrowingOptimalRisk_tendsto {K : ℕ → ℕ}
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 1))
    (hd : Tendsto (fun C : ℕ => (C : ℝ) - K C) atTop atTop) :
    Tendsto (fun C => feasibleOptimalRisk C (K C)) atTop (𝓝 (1 / 80)) := by
  have hKC : ∀ᶠ C in atTop, K C ≤ C := by
    filter_upwards [hd.eventually (eventually_ge_atTop (0 : ℝ))] with C h
    exact_mod_cast (show (K C : ℝ) ≤ C by linarith)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hl := feasibleFullMSE_eventually_ge_feasible_floor (by norm_num : (0 : ℝ) < 1)
    hKC hr (show 0 < ε / 2 by positivity)
  have hu := Metric.tendsto_nhds.1 (feasibleGrowingCanonicalRisk_tendsto hr hd) ε hε
  filter_upwards [hl, hu] with C hl hu
  have hb : BddBelow (Set.range (feasibleFullMSE C (K C))) :=
    ⟨0, fun x ⟨s, hs⟩ => by rw [← hs]; exact feasibleFullMSE_nonneg_global C (K C) s⟩
  have hlo : 1 / 80 - ε / 2 ≤ feasibleOptimalRisk C (K C) :=
    le_csInf ⟨_, ⟨0, rfl⟩⟩ (fun x ⟨s, hs⟩ => by rw [← hs]; simpa only [one_pow] using hl s)
  have hhi : feasibleOptimalRisk C (K C) ≤ feasibleFullMSE C (K C)
      (feasibleGrowingDegree C (K C)) :=
    csInf_le hb ⟨_, rfl⟩
  rw [Real.dist_eq] at hu ⊢
  have hh := (abs_lt.mp hu).2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end
end NRRGProportionalCutoff
