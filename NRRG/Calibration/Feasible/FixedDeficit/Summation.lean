import NRRG.Calibration.Feasible.FixedDeficit.Geometric
import Mathlib.Analysis.Normed.Group.Tannery

/-! Collection I — Phase III.4C.2: dominated summation convergence. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

/-- Positive normalized power implies eventually at least unit power. -/
theorem fixedDeficitPower_eventually_ge_one {p : ℕ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau)) :
    ∀ᶠ C in atTop, 1 ≤ p C := by
  have he : ∀ᶠ C in atTop, tau / 2 < p C / (C : ℝ) :=
    hr.eventually (lt_mem_nhds (show tau / 2 < tau by linarith))
  have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 / tau))
  filter_upwards [he, hc, eventually_ge_atTop (1 : ℕ)] with C he hc hC
  have hcpos : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hmul := (lt_div_iff₀ hcpos).1 he
  have hlow := mul_le_mul_of_nonneg_left hc (show 0 ≤ tau / 2 by positivity)
  have hunit : tau / 2 * (2 / tau) = 1 := by field_simp
  rw [hunit] at hlow
  exact hlow.trans hmul.le

/-- Dominated convergence of the shifted terminal profile. -/
theorem fixedDeficitShiftedSum_tendsto {p : ℕ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau))
    (d : ℕ) :
    Tendsto (fun C : ℕ => ∑' j : ℕ, ((↑(C - (j + d)) : ℝ) / (C : ℝ)) ^ p C)
      atTop (𝓝 (Real.exp (-((d : ℝ) * tau)) * (1 - Real.exp (-tau))⁻¹)) := by
  let f : ℕ → ℕ → ℝ := fun C j => ((↑(C - (j + d)) : ℝ) / (C : ℝ)) ^ p C
  let g : ℕ → ℝ := fun j => Real.exp (-(((j + d : ℕ) : ℝ) * (tau / 2)))
  let l : ℕ → ℝ := fun j => Real.exp (-(((j + d : ℕ) : ℝ) * tau))
  have hg : Summable g := (fixedDeficitExp_shift_hasSum (show 0 < tau / 2 by positivity) d).summable
  have hl : ∀ j : ℕ, Tendsto (fun C => f C j) atTop (𝓝 (l j)) :=
    fun j => fixedDeficitRankPower_tendsto (fixedDeficitPower_eventually_ge_one htau hr) hr (j + d)
  have hb : ∀ᶠ C in atTop, ∀ j : ℕ, ‖f C j‖ ≤ g j := by
    filter_upwards [fixedDeficitRankPower_eventually_dominated htau hr] with C hC
    intro j
    dsimp [f, g]
    rw [abs_of_nonneg (hC (j + d)).1]
    exact (hC (j + d)).2
  have hsum : Tendsto (fun C => ∑' j, f C j) atTop (𝓝 (∑' j, l j)) := by
    exact tendsto_tsum_of_dominated_convergence
      (f := f) (g := l) (bound := g) hg hl hb
  have he : (∑' j, l j) = Real.exp (-((d : ℝ) * tau)) * (1 - Real.exp (-tau))⁻¹ :=
    (fixedDeficitExp_shift_hasSum htau d).tsum_eq
  rw [he] at hsum
  exact hsum

/-- The unshifted terminal profile has the full geometric normalization. -/
theorem fixedDeficitFullSum_tendsto {p : ℕ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau)) :
    Tendsto (fun C : ℕ => ∑' j : ℕ, ((↑(C - j) : ℝ) / (C : ℝ)) ^ p C)
      atTop (𝓝 (1 - Real.exp (-tau))⁻¹) := by
  simpa only [Nat.add_zero, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]
    using fixedDeficitShiftedSum_tendsto htau hr 0

end
end NRRGProportionalCutoff
