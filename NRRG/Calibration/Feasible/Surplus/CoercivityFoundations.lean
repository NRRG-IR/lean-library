import NRRG.Calibration.Feasible.Surplus.Asymptotics

/-! Collection I — Phase III.5F.4D.5A.1: finite surplus coercivity foundations. -/
namespace NRRGProportionalCutoff
noncomputable section

/-- Total normalized mass is at least one in the supercapacity regime. -/
theorem feasibleSurplusAmplitude_ge_one (C d : ℕ) (hC : 0 < C) (s : ℝ) :
    1 ≤ harmonic (C + d) s / harmonic C s := by
  rw [harmonic_eq_powerSum, harmonic_eq_powerSum]
  apply (le_div_iff₀ (powerSum_pos hC s)).2
  rw [one_mul]
  unfold powerSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact Finset.mem_range.mpr (by have h := Finset.mem_range.mp hi; omega)
  · intro i _ _
    positivity

/-- The full-cutoff concentration controls the squared normalized mass. -/
theorem feasibleSurplusAmplitude_sq_le (C d : ℕ) (_hC : 0 < C) (s : ℝ) :
    (harmonic (C + d) s / harmonic C s) ^ 2 ≤
      ((C + d : ℕ) : ℝ) * (harmonic (C + d) (2 * s) / harmonic C s ^ 2) := by
  rw [div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (feasibleHarmonic_prefix_sq_le (C + d) (C + d) le_rfl s) (sq_nonneg _)

/-- Compensation is controlled globally by the full-cutoff concentration. -/
theorem feasibleSurplusCompensation_sqrt_le (C d : ℕ) (hC : 0 < C) (s : ℝ) :
    feasibleEulerProduct (C + d) s 1 / harmonic C s ≤
      2 * Real.sqrt (((C + d : ℕ) : ℝ) *
        (harmonic (C + d) (2 * s) / harmonic C s ^ 2)) := by
  have hH : 0 < harmonic C s := by
    rw [harmonic_eq_powerSum]
    exact powerSum_pos hC s
  have hK : 0 < harmonic (C + d) s := by
    rw [harmonic_eq_powerSum]
    exact powerSum_pos (by omega) s
  let A := harmonic (C + d) s / harmonic C s
  let Q := ((C + d : ℕ) : ℝ) * (harmonic (C + d) (2 * s) / harmonic (C + d) s ^ 2)
  have hA : 0 ≤ A := div_nonneg hK.le hH.le
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    have hp : 0 < harmonic (C + d) (2 * s) := by
      rw [harmonic_eq_powerSum]
      exact powerSum_pos (by omega) (2 * s)
    positivity
  have he : Q * A ^ 2 = ((C + d : ℕ) : ℝ) *
      (harmonic (C + d) (2 * s) / harmonic C s ^ 2) := by
    dsimp [Q, A]
    field_simp [hH.ne', hK.ne']
  rw [feasibleSurplusCompensation_transfer C d hC s, ← he,
    Real.sqrt_mul hQ, Real.sqrt_sq_eq_abs, abs_of_nonneg hA]
  simpa only [A, Q, mul_assoc] using
    (mul_le_mul_of_nonneg_right
      (feasibleHarmonicCompensation_sqrt_le (C + d) (by omega) s) hA)

/-- A nonnegative amplitude slope cannot create an unbounded negative term. -/
theorem feasibleSurplusAmplitudeTerm_lower {c d A A0 p r : ℝ}
    (hc : 0 < c) (hd : 0 ≤ d) (hA : 1 ≤ A)
    (hA0 : A0 = 1 + d / c) (hA2 : A0 ≤ 2)
    (hp : 0 ≤ p) (hp' : p ≤ 6) (hr : 0 ≤ r)
    (hslope : r ≤ p * (1 + A0)) :
    -24 * d ≤ c * (p * (A + A0) - r) * (A - A0) := by
  have h0 : 0 ≤ p * (A + A0) - r := by
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hA)]
  by_cases h : A0 ≤ A
  · have hh := mul_nonneg (mul_nonneg hc.le h0) (sub_nonneg.mpr h)
    linarith
  · have hlt := lt_of_not_ge h
    have hupper : p * (A + A0) - r ≤ 24 := by
      have hh : 0 ≤ 4 - (A + A0) := by linarith
      nlinarith [mul_nonneg hp hh]
    have hdiff : -d ≤ c * (A - A0) := by
      have hh : c * (A0 - 1) = d := by
        rw [hA0]
        field_simp [hc.ne']; ring
      nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hA)]
    have hh := mul_nonneg h0 (show 0 ≤ c * (A - A0) + d by linarith)
    have hh' := mul_nonneg hd (show 0 ≤ 24 - (p * (A + A0) - r) by linarith)
    nlinarith

/-- A global quadratic-minus-square-root lower bound forces bounded concentration. -/
theorem feasibleSurplusConcentration_le_of_lower {Q M D R : ℝ}
    (hQ : 0 ≤ Q) (hR : Q / 4 - 5 * Real.sqrt Q - D ≤ R)
    (hM : R ≤ M) :
    Q ≤ 8 * (M + D + 50) := by
  have hs := Real.sq_sqrt hQ
  nlinarith [sq_nonneg (Real.sqrt Q - 20)]

end
end NRRGProportionalCutoff
