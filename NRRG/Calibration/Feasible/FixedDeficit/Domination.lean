import NRRG.Calibration.Feasible.FixedDeficit.Profiles

/-! Collection I — Phase III.4B: uniform geometric domination. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- Exponential majorization of a positive moving power. -/
theorem fixedDeficitPower_le_exp {x p : ℝ} (hx : x < 1) (hp : 0 ≤ p) :
    (1 - x) ^ p ≤ Real.exp (-(p * x)) := by
  rw [Real.rpow_def_of_pos (sub_pos.mpr hx)]
  apply Real.exp_le_exp.mpr
  calc
    Real.log (1 - x) * p ≤ (-x) * p :=
      mul_le_mul_of_nonneg_right (boundaryLog_bounds hx).2 hp
    _ = -(p * x) := by ring

/-- Uniform finite-capacity domination, including offsets outside the rank range. -/
theorem fixedDeficitRankPower_bounds {C j : ℕ} {p a : ℝ}
    (hC : 0 < C) (hp : 0 < p) (ha : a ≤ p / (C : ℝ)) :
    0 ≤ ((↑(C - j) : ℝ) / (C : ℝ)) ^ p ∧
      ((↑(C - j) : ℝ) / (C : ℝ)) ^ p ≤ Real.exp (-((j : ℝ) * a)) := by
  have hc : 0 < (C : ℝ) := by exact_mod_cast hC
  constructor
  · exact Real.rpow_nonneg (by positivity) _
  · by_cases hj : j < C
    · have hjr : (j : ℝ) < (C : ℝ) := by exact_mod_cast hj
      have hx : (j : ℝ) / (C : ℝ) < 1 := (div_lt_one hc).2 hjr
      have he : (↑(C - j) : ℝ) / (C : ℝ) = 1 - (j : ℝ) / (C : ℝ) := by
        rw [Nat.cast_sub hj.le, sub_div, div_self hc.ne']
      rw [he]
      apply (fixedDeficitPower_le_exp hx hp.le).trans
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ (j : ℝ) by positivity)
      have heq : p * ((j : ℝ) / (C : ℝ)) = (j : ℝ) * (p / (C : ℝ)) := by ring
      rw [heq]
      linarith only [hm]
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hj), Nat.cast_zero, zero_div,
        Real.zero_rpow hp.ne']
      exact (Real.exp_pos _).le

/-- One eventual bound holds simultaneously for every terminal offset. -/
theorem fixedDeficitRankPower_eventually_dominated {p : ℕ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau)) :
    ∀ᶠ C in atTop, ∀ j : ℕ,
      0 ≤ ((↑(C - j) : ℝ) / (C : ℝ)) ^ p C ∧
      ((↑(C - j) : ℝ) / (C : ℝ)) ^ p C ≤ Real.exp (-((j : ℝ) * (tau / 2))) := by
  have he : ∀ᶠ C in atTop, tau / 2 < p C / (C : ℝ) :=
    hr.eventually (lt_mem_nhds (show tau / 2 < tau by linarith))
  filter_upwards [eventually_ge_atTop (1 : ℕ), he] with C hc hratio
  have hC : 0 < C := by omega
  have hc' : 0 < (C : ℝ) := by exact_mod_cast hC
  have hp : 0 < p C := by
    have h := (lt_div_iff₀ hc').1 hratio
    exact lt_trans (mul_pos (by linarith : 0 < tau / 2) hc') h
  intro j
  exact fixedDeficitRankPower_bounds hC hp hratio.le

end
end NRRGProportionalCutoff
