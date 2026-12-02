import NRRG.Cutoff.PolynomialSuperlinear.Principal.OffDiagonal.SecondOrder

/-!
# Inverse polynomial-cutoff ratio

The ceiling cutoff `K_C = ceil(C^p)` is asymptotically equivalent to
`C^p`. This module establishes the inverse ratio and its square, which
transfer cutoff-normalized moment coefficients to pure power scales.
-/

namespace NRRGProportionalCutoff

open Filter
noncomputable section

/-- The inverse of the polynomial cutoff ratio tends to one. -/
theorem polynomial_cutoff_inverse_ratio_tendsto_one
    (p : ℝ) (hp : 0 < p) :
    Tendsto
      (fun C : ℕ =>
        1 / ((Nat.ceil ((C : ℝ) ^ p) : ℝ) / (C : ℝ) ^ p))
      atTop (nhds 1) := by
  have h := polynomial_cutoff_ratio_tendsto_one p hp
  have h' := h.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  simpa only [one_div, inv_one] using h'

/-- The unrounded polynomial cutoff divided by the ceiling cutoff
    converges to one. -/
theorem polynomial_power_div_cutoff_tendsto_one
    (p : ℝ) (hp : 0 < p) :
    Tendsto
      (fun C : ℕ =>
        (C : ℝ) ^ p / (Nat.ceil ((C : ℝ) ^ p) : ℝ))
      atTop (nhds 1) := by
  have h := polynomial_cutoff_inverse_ratio_tendsto_one p hp
  apply Filter.Tendsto.congr' _ h
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with C hC
  simp only [one_div_div]

/-- The square of the unrounded-to-rounded cutoff ratio tends to one. -/
theorem polynomial_power_div_cutoff_sq_tendsto_one
    (p : ℝ) (hp : 0 < p) :
    Tendsto
      (fun C : ℕ =>
        ((C : ℝ) ^ p / (Nat.ceil ((C : ℝ) ^ p) : ℝ)) ^ 2)
      atTop (nhds 1) := by
  have h := polynomial_power_div_cutoff_tendsto_one p hp
  simpa using h.pow 2

end
end NRRGProportionalCutoff
