import NRRG.Calibration.Feasible.FixedDeficit.Domination

/-! Collection I — Phase III.4C.1: geometric summation foundations. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

/-- The exponential offset profile is a geometric sequence. -/
theorem fixedDeficitExp_eq_pow (a : ℝ) (j : ℕ) :
    Real.exp (-((j : ℝ) * a)) = (Real.exp (-a)) ^ j := by
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

/-- The geometric ratio lies strictly between zero and one. -/
theorem fixedDeficitGeometricRatio_bounds {a : ℝ} (ha : 0 < a) :
    0 < Real.exp (-a) ∧ Real.exp (-a) < 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr ha)

/-- Exact sum of the exponential offset profile. -/
theorem fixedDeficitExp_hasSum {a : ℝ} (ha : 0 < a) :
    HasSum (fun j : ℕ => Real.exp (-((j : ℝ) * a)))
      (1 - Real.exp (-a))⁻¹ := by
  have hb := fixedDeficitGeometricRatio_bounds ha
  have h := hasSum_geometric_of_norm_lt_one
    (show ‖Real.exp (-a)‖ < 1 by
      rw [Real.norm_eq_abs, abs_of_pos hb.1]
      exact hb.2)
  simpa only [fixedDeficitExp_eq_pow] using h

/-- Summability of every positive exponential majorant. -/
theorem fixedDeficitExp_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℕ => Real.exp (-((j : ℝ) * a))) :=
  (fixedDeficitExp_hasSum ha).summable

/-- Exact shifted geometric sum, including zero deficit. -/
theorem fixedDeficitExp_shift_hasSum {a : ℝ} (ha : 0 < a) (d : ℕ) :
    HasSum (fun j : ℕ => Real.exp (-(((j + d : ℕ) : ℝ) * a)))
      (Real.exp (-((d : ℝ) * a)) * (1 - Real.exp (-a))⁻¹) := by
  have h := (fixedDeficitExp_hasSum ha).mul_left (Real.exp (-((d : ℝ) * a)))
  convert h using 1
  ext j
  rw [Nat.cast_add, ← Real.exp_add]
  congr 1
  ring

/-- The squared exponential profile is the profile at twice the rate. -/
theorem fixedDeficitExp_square (a : ℝ) (j : ℕ) :
    Real.exp (-((j : ℝ) * a)) ^ 2 = Real.exp (-((j : ℝ) * (2 * a))) := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

end
end NRRGProportionalCutoff
