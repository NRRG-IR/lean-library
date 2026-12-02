import NRRG.Calibration.Feasible.Capacity.GrowingDeficit

/-! Collection I — Phase III.4A: terminal rank profiles. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- A fixed terminal offset has vanishing relative size. -/
theorem fixedDeficitRatio_tendsto (j : ℕ) :
    Tendsto (fun C : ℕ => (j : ℝ) / (C : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (j : ℝ)
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using h

/-- The unnormalized terminal rank profile converges to a geometric profile. -/
theorem fixedDeficitPower_tendsto {p : ℕ → ℝ} {tau : ℝ}
    (hp : ∀ᶠ C in atTop, 1 ≤ p C)
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau))
    (j : ℕ) :
    Tendsto (fun C : ℕ => (1 - (j : ℝ) / (C : ℝ)) ^ p C)
      atTop (𝓝 (Real.exp (-((j : ℝ) * tau)))) := by
  have hx := fixedDeficitRatio_tendsto j
  have hm : Tendsto (fun C : ℕ => (p C - 1) * ((j : ℝ) / (C : ℝ)))
      atTop (𝓝 ((j : ℝ) * tau)) := by
    have h := (hr.const_mul (j : ℝ)).sub hx
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with C
    simp only [div_eq_mul_inv]
    ring
  have hn : ∀ᶠ C in atTop, 0 ≤ p C - 1 := hp.mono fun _ h => sub_nonneg.mpr h
  have h := boundaryRatioPower_tendsto hx hn hm
  simpa only [sub_add_cancel] using h

/-- The same profile expressed using natural terminal rank subtraction. -/
theorem fixedDeficitRankPower_tendsto {p : ℕ → ℝ} {tau : ℝ}
    (hp : ∀ᶠ C in atTop, 1 ≤ p C)
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau))
    (j : ℕ) :
    Tendsto (fun C : ℕ => ((↑(C - j) : ℝ) / (C : ℝ)) ^ p C)
      atTop (𝓝 (Real.exp (-((j : ℝ) * tau)))) := by
  apply (fixedDeficitPower_tendsto hp hr j).congr'
  filter_upwards [eventually_ge_atTop (max j 1)] with C hc
  have hj : j ≤ C := le_trans (le_max_left _ _) hc
  have hC : 1 ≤ C := le_trans (le_max_right _ _) hc
  have hc' : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  rw [Nat.cast_sub hj]
  congr 1
  field_simp

end
end NRRGProportionalCutoff
