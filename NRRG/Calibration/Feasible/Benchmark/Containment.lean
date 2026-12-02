import NRRG.Calibration.Feasible.Benchmark.FiniteGrid
import NRRG.Calibration.Feasible.Surplus.CompactContainment

/-! # Containment -/

namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

/-- A uniform lower bound on the centered, scaled query risk. -/
theorem feasibleFullMSE_surplus_scaled_lower (d : ℕ) :
    ∀ᶠ C : ℕ in atTop, ∀ s : ℝ,
      -(24*(d : ℝ)+57) ≤
        6*(C : ℝ)*(feasibleFullMSE C (C+d) s-feasibleFullMSE C (C+d) 0) := by
  filter_upwards [feasibleFullMSE_surplus_concentration_sublevel d (-(24*(d : ℝ)+57)),
    eventually_ge_atTop (1 : ℕ)] with C h hC
  intro s
  by_contra hn
  have hh := h s (le_of_lt (lt_of_not_ge hn))
  have hp : 0 < harmonic (C+d) (2*s) := by
    rw [harmonic_eq_powerSum]
    exact powerSum_pos (by omega) _
  have hq : 0 ≤ ((C+d : ℕ) : ℝ)*(harmonic (C+d) (2*s)/harmonic C s^2) := by positivity
  linarith

/-- The lower bound survives translation to a common growth index. -/
theorem feasibleBenchmarkShiftedMSE_lower (a d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
      -(24*(d : ℝ)+57) ≤
        6*(n : ℝ)*(feasibleFullMSE (n+a) (n+a+d) s-feasibleFullMSE (n+a) (n+a+d) 0) := by
  have h := (feasibleBenchmarkShift_tendsto a).eventually (feasibleFullMSE_surplus_scaled_lower d)
  filter_upwards [h] with n hn
  intro s
  let x := feasibleFullMSE (n+a) (n+a+d) s-feasibleFullMSE (n+a) (n+a+d) 0
  have hh : -(24*(d : ℝ)+57) ≤ 6*((n+a : ℕ) : ℝ)*x := hn s
  change -(24*(d : ℝ)+57) ≤ 6*(n : ℝ)*x
  by_cases hx : 0 ≤ x
  · have hp : 0 ≤ 6*(n : ℝ)*x := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) d]
  · have hp := mul_nonneg (show 0 ≤ (a : ℝ) by positivity) (show 0 ≤ -x by linarith)
    rw [Nat.cast_add] at hh
    nlinarith

/-- A common-index query sublevel is eventually contained in a compact interval. -/
theorem feasibleBenchmarkShiftedMSE_containment (a d : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ l r : ℝ, l < 0 ∧ 0 < r ∧ r < 1/2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
        6*(n : ℝ)*(feasibleFullMSE (n+a) (n+a+d) s-feasibleFullMSE (n+a) (n+a+d) 0) ≤ M →
        l < s ∧ s < r := by
  obtain ⟨l,r,hl,hr,hr',hc⟩ := feasibleFullMSE_surplus_compact_containment d (2*M)
  refine ⟨l,r,hl,hr,hr',?_⟩
  have h := (feasibleBenchmarkShift_tendsto a).eventually hc
  filter_upwards [h, eventually_ge_atTop a] with n hn hna
  intro s hs
  apply hn s
  let x := feasibleFullMSE (n+a) (n+a+d) s-feasibleFullMSE (n+a) (n+a+d) 0
  change 6*(n : ℝ)*x ≤ M at hs
  change 6*((n+a : ℕ) : ℝ)*x ≤ 2*M
  rw [Nat.cast_add]
  by_cases hx : 0 ≤ x
  · have ha : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hna
    have hp := mul_nonneg (sub_nonneg.mpr ha) hx
    nlinarith
  · have hp : 6*((n : ℝ)+(a : ℝ))*x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hx)
    nlinarith

end
end NRRGProportionalCutoff
