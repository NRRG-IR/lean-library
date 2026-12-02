import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.LimitProfile
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Equilibrium -/

namespace NRRGProportionalCutoff
noncomputable section

/-- The optimal finite logarithmic perturbation. -/
def principalLogarithmicEquilibrium (p : ℝ) : ℝ :=
  Real.log ((p - 1) / (3 * principalLogarithmicDiagonalCoefficient p)) / (2 * p)

/-- Exact balance of the two antagonist contributions. -/
theorem principal_logarithmic_equilibrium_balance (p : ℝ) (hp : 1 < p) :
    principalLogarithmicDiagonalCoefficient p *
      Real.exp (2 * principalLogarithmicEquilibrium p) =
    (p - 1) * ((1 / 3) * Real.exp (-2 * (p - 1) * principalLogarithmicEquilibrium p)) := by
  let D := principalLogarithmicDiagonalCoefficient p
  let q := principalLogarithmicEquilibrium p
  have hD : 0 < D := principal_logarithmic_diagonal_coefficient_pos p hp
  have hp0 : 0 < p := by linarith
  have hr : 0 < (p - 1) / (3 * D) := div_pos (by linarith) (by positivity)
  have hq : 2 * p * q = Real.log ((p - 1) / (3 * D)) := by
    dsimp [q, principalLogarithmicEquilibrium, D]
    field_simp [ne_of_gt hp0]
  have he : Real.exp (2 * p * q) = (p - 1) / (3 * D) := by
    rw [hq, Real.exp_log hr]
  change D * Real.exp (2 * q) = (p - 1) * ((1 / 3) * Real.exp (-2 * (p - 1) * q))
  have hx : Real.exp (2 * q) = Real.exp (2 * p * q) * Real.exp (-2 * (p - 1) * q) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hx, he]
  field_simp [ne_of_gt hD]

/-- Every distinct perturbation has strictly larger limiting coefficient. -/
theorem principal_logarithmic_equilibrium_strict_min (p t : ℝ) (hp : 1 < p)
    (ht : t ≠ principalLogarithmicEquilibrium p) :
    principalLogarithmicProfile p (principalLogarithmicEquilibrium p) <
      principalLogarithmicProfile p t := by
  let q := principalLogarithmicEquilibrium p
  let A := principalLogarithmicDiagonalCoefficient p * Real.exp (2 * q)
  let B := (1 / 3 : ℝ) * Real.exp (-2 * (p - 1) * q)
  let h := t - q
  have hA : 0 < A := mul_pos (principal_logarithmic_diagonal_coefficient_pos p hp) (Real.exp_pos _)
  have hB : 0 < B := mul_pos (by norm_num) (Real.exp_pos _)
  have hbal : A = (p - 1) * B := principal_logarithmic_equilibrium_balance p hp
  have hh : h ≠ 0 := sub_ne_zero.mpr ht
  have hx : 2 * h ≠ 0 := mul_ne_zero (by norm_num) hh
  have h1 : 1 + 2 * h < Real.exp (2 * h) := by
    linarith [Real.add_one_lt_exp hx]
  have h2 : 1 + (-2 * (p - 1) * h) ≤ Real.exp (-2 * (p - 1) * h) := by
    linarith [Real.add_one_le_exp (-2 * (p - 1) * h)]
  have h3 := mul_lt_mul_of_pos_left h1 hA
  have h4 := mul_le_mul_of_nonneg_left h2 hB.le
  have hcancel : A * (1 + 2 * h) + B * (1 + (-2 * (p - 1) * h)) = A + B := by
    rw [hbal]
    ring
  have hsum : A + B < A * Real.exp (2 * h) + B * Real.exp (-2 * (p - 1) * h) := by
    rw [← hcancel]
    exact add_lt_add_of_lt_of_le h3 h4
  change A + B < principalLogarithmicProfile p t
  have he1 : 2 * t = 2 * q + 2 * h := by dsimp [h]; ring
  have he2 : -2 * (p - 1) * t = -2 * (p - 1) * q + -2 * (p - 1) * h := by dsimp [h]; ring
  unfold principalLogarithmicProfile
  rw [he1, he2, Real.exp_add, Real.exp_add]
  simpa only [A, B, mul_assoc] using hsum

/-- Global minimality. -/
theorem principal_logarithmic_equilibrium_min (p t : ℝ) (hp : 1 < p) :
    principalLogarithmicProfile p (principalLogarithmicEquilibrium p) ≤
      principalLogarithmicProfile p t := by
  by_cases ht : t = principalLogarithmicEquilibrium p
  · rw [ht]
  · exact (principal_logarithmic_equilibrium_strict_min p t hp ht).le

/-- Equality characterizes the unique minimizer. -/
theorem principal_logarithmic_equilibrium_eq_iff (p t : ℝ) (hp : 1 < p) :
    principalLogarithmicProfile p t = principalLogarithmicProfile p
        (principalLogarithmicEquilibrium p) ↔
      t = principalLogarithmicEquilibrium p := by
  constructor
  · intro he
    by_contra ht
    exact (ne_of_lt (principal_logarithmic_equilibrium_strict_min p t hp ht)) he.symm
  · intro ht
    rw [ht]

end
end NRRGProportionalCutoff
