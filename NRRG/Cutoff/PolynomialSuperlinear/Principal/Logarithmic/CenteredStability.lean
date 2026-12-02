import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.RelativeProfile

/-! # Centered Stability -/

namespace NRRGProportionalCutoff
noncomputable section

/-- The centered profile is independent of the zeta coefficient. -/
theorem principal_logarithmic_centered_profile (p u : ℝ) (hp : 1 < p) :
    principalLogarithmicProfile p (principalLogarithmicEquilibrium p + u) /
      principalLogarithmicProfile p (principalLogarithmicEquilibrium p) =
    ((p - 1) / p) * Real.exp (2 * u) +
      (1 / p) * Real.exp (-2 * (p - 1) * u) := by
  obtain ⟨hd, ho⟩ := principal_logarithmic_equilibrium_proportions p hp
  let q := principalLogarithmicEquilibrium p
  let L := principalLogarithmicProfile p q
  change principalLogarithmicProfile p (q + u) / L = _
  have h1 : 2 * (q + u) = 2 * q + 2 * u := by ring
  have h2 : -2 * (p - 1) * (q + u) =
      -2 * (p - 1) * q + -2 * (p - 1) * u := by ring
  calc
    principalLogarithmicProfile p (q + u) / L =
        (principalLogarithmicDiagonalCoefficient p * Real.exp (2 * q) / L) *
          Real.exp (2 * u) +
        ((1 / 3) * Real.exp (-2 * (p - 1) * q) / L) *
          Real.exp (-2 * (p - 1) * u) := by
      unfold principalLogarithmicProfile at ⊢
      rw [h1, h2, Real.exp_add, Real.exp_add]
      ring
    _ = _ := by rw [show principalLogarithmicDiagonalCoefficient p * Real.exp (2 * q) / L = (p -
        1) / p from hd,
      show (1 / 3) * Real.exp (-2 * (p - 1) * q) / L = 1 / p from ho]

/-- An elementary quadratic exponential bound, obtained by squaring the tangent bound. -/
theorem principal_exp_quadratic_lower (x : ℝ) (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 4 ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x / 2)
  have ha : 0 ≤ 1 + x / 2 := by linarith
  have hb : 1 + x / 2 ≤ Real.exp (x / 2) := by linarith
  have hm := mul_le_mul hb hb ha (Real.exp_pos _).le
  have he : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hm
  nlinarith

/-- A positive global quadratic stability coefficient. -/
def principalLogarithmicStabilityConstant (p : ℝ) : ℝ :=
  min ((p - 1) / p) ((p - 1) ^ 2 / p)

theorem principal_logarithmic_stability_constant_pos (p : ℝ) (hp : 1 < p) :
    0 < principalLogarithmicStabilityConstant p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  unfold principalLogarithmicStabilityConstant
  exact lt_min (div_pos hp1 hp0) (div_pos (pow_pos hp1 _) hp0)

/-- Global quadratic stability, without any boundedness restriction on displacement. -/
theorem principal_logarithmic_centered_stability (p u : ℝ) (hp : 1 < p) :
    1 + principalLogarithmicStabilityConstant p * u ^ 2 ≤
      principalLogarithmicProfile p (principalLogarithmicEquilibrium p + u) /
        principalLogarithmicProfile p (principalLogarithmicEquilibrium p) := by
  rw [principal_logarithmic_centered_profile p u hp]
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have ha : 0 ≤ (p - 1) / p := (div_pos hp1 hp0).le
  have hb : 0 ≤ (1 : ℝ) / p := (div_pos (by norm_num) hp0).le
  have hsum : (p - 1) / p + 1 / p = 1 := by field_simp [ne_of_gt hp0]; ring
  have hcancel : ((p - 1) / p) * (2 * u) + (1 / p) * (-2 * (p - 1) * u) = 0 := by ring
  by_cases hu : 0 ≤ u
  · have h1 := mul_le_mul_of_nonneg_left (principal_exp_quadratic_lower (2 * u) (by linarith)) ha
    have h2 : 1 + (-2 * (p - 1) * u) ≤ Real.exp (-2 * (p - 1) * u) := by
      linarith [Real.add_one_le_exp (-2 * (p - 1) * u)]
    have h3 := mul_le_mul_of_nonneg_left h2 hb
    have h4 := mul_le_mul_of_nonneg_right (min_le_left ((p - 1) / p) ((p -
        1) ^ 2 / p)) (sq_nonneg u)
    unfold principalLogarithmicStabilityConstant
    nlinarith only [h1, h3, h4, hsum, hcancel]
  · have hx : 0 ≤ -2 * (p - 1) * u := mul_nonneg_of_nonpos_of_nonpos
      (by linarith) (le_of_lt (lt_of_not_ge hu))
    have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
    have h2 := mul_le_mul_of_nonneg_left h1 ha
    have h3 := mul_le_mul_of_nonneg_left (principal_exp_quadratic_lower _ hx) hb
    have h4 := mul_le_mul_of_nonneg_right (min_le_right ((p - 1) / p) ((p -
        1) ^ 2 / p)) (sq_nonneg u)
    unfold principalLogarithmicStabilityConstant
    have hquad : (1 / p) * ((-2 * (p - 1) * u) ^ 2 / 4) =
        ((p - 1) ^ 2 / p) * u ^ 2 := by ring
    have hexpand : (1 / p) * (1 + -2 * (p - 1) * u +
        (-2 * (p - 1) * u) ^ 2 / 4) =
        1 / p + (1 / p) * (-2 * (p - 1) * u) +
          ((p - 1) ^ 2 / p) * u ^ 2 := by
      rw [mul_add, mul_add, hquad]
      ring
    rw [hexpand] at h3
    rw [mul_add] at h2
    linarith only [h2, h3, h4, hsum, hcancel]

end
end NRRGProportionalCutoff
