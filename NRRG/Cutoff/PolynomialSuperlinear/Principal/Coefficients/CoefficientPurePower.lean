import NRRG.Cutoff.PolynomialSuperlinear.Principal.Diagonal.PowerScale

/-!
# Pure-power asymptotics of the principal moment coefficients

For a superlinear cutoff `K_C = ceil (C ^ p)`, the diagonal and
pair coefficients have respective scales `C ^ (1-p)` and
`C ^ (2-2*p)`.
-/

namespace NRRGProportionalCutoff

open Filter
noncomputable section

/-- The unrounded sampling density is a negative real power. -/
theorem polynomial_density_eq_rpow (C : ℕ) (p : ℝ)
    (hC : 0 < C) :
    (C : ℝ) / ((C : ℝ) ^ p) = (C : ℝ) ^ (1 - p) := by
  have hc : (0 : ℝ) < C := by exact_mod_cast hC
  rw [Real.rpow_sub hc]
  simp only [Real.rpow_one]

/-- The square of the unrounded density is its doubled exponent. -/
theorem polynomial_density_sq_eq_rpow (C : ℕ) (p : ℝ)
    (hC : 0 < C) :
    ((C : ℝ) / ((C : ℝ) ^ p)) ^ 2 =
      (C : ℝ) ^ (2 - 2 * p) := by
  rw [polynomial_density_eq_rpow C p hC]
  have hc : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  calc
    ((C : ℝ) ^ (1 - p)) ^ 2 =
        (C : ℝ) ^ ((1 - p) * (2 : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_mul (le_of_lt hc) (1 - p) (2 : ℝ)).symm
    _ = (C : ℝ) ^ (2 - 2 * p) := by
      congr 1
      ring

/-- The diagonal coefficient normalized by its pure-power scale. -/
theorem polynomial_diagonal_pure_power_tendsto_half
    (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ =>
      (((C : ℝ) / (2 * (Nat.ceil ((C : ℝ) ^ p) : ℝ)) -
        ((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
            ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))) /
        ((C : ℝ) ^ (1 - p))))
      atTop (nhds (1 / 2 : ℝ)) := by
  apply Filter.Tendsto.congr' _
    (polynomial_diagonal_polynomial_density_tendsto_half p hp)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with C hC
  rw [polynomial_density_eq_rpow C p (by omega)]

/-- The pair coefficient normalized by its pure-power scale. -/
theorem polynomial_offDiagonal_pure_power_tendsto_third
    (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ =>
      (((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
          ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))) /
        ((C : ℝ) ^ (2 - 2 * p)))
      atTop (nhds (1 / 3 : ℝ)) := by
  apply Filter.Tendsto.congr' _
    (polynomial_offDiagonal_polynomial_density_tendsto_third p hp)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with C hC
  rw [polynomial_density_sq_eq_rpow C p (by omega)]

end
end NRRGProportionalCutoff
