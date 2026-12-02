import NRRG.Cutoff.PolynomialSuperlinear.Principal.OffDiagonal.PowerScale

/-!
# Polynomial-density scale of the diagonal coefficient

For `K_C = ceil (C^p)` with `p > 1`, the diagonal coefficient
`a(C,K_C) = C/(2*K_C) - C*(C-1)/(3*K_C*(K_C-1))`
normalized by the unrounded density `C/C^p` tends to `1/2`.
-/

namespace NRRGProportionalCutoff

open Filter
noncomputable section

/-- The diagonal coefficient has leading scale `C / C^p` and
asymptotic constant `1/2`. -/
theorem polynomial_diagonal_polynomial_density_tendsto_half
    (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ =>
      (((C : ℝ) / (2 * (Nat.ceil ((C : ℝ) ^ p) : ℝ)) -
        ((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
            ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))) /
        ((C : ℝ) / ((C : ℝ) ^ p))))
      atTop (nhds (1 / 2 : ℝ)) := by
  let K : ℕ → ℕ := fun C => Nat.ceil ((C : ℝ) ^ p)
  let a : ℕ → ℝ := fun C =>
    (C : ℝ) / (2 * (K C : ℝ)) -
      ((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (K C : ℝ) * ((K C : ℝ) - 1))
  have hcoeff : Tendsto (fun C : ℕ =>
      a C / ((C : ℝ) / (K C : ℝ)))
      atTop (nhds (1 / 2 : ℝ)) :=
    polynomial_diagonal_coefficient_normalized_tendsto_half p hp
  have hcutoff : Tendsto (fun C : ℕ =>
      (C : ℝ) ^ p / (K C : ℝ))
      atTop (nhds (1 : ℝ)) :=
    polynomial_power_div_cutoff_tendsto_one p (by linarith)
  have hprod : Tendsto (fun C : ℕ =>
      (a C / ((C : ℝ) / (K C : ℝ))) *
        ((C : ℝ) ^ p / (K C : ℝ)))
      atTop (nhds (1 / 2 : ℝ)) := by
    convert hcoeff.mul hcutoff using 1; norm_num
  apply Filter.Tendsto.congr' _ hprod
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
  have hc : (C : ℝ) ≠ 0 := by
    exact_mod_cast (show C ≠ 0 by omega)
  have hcp : (C : ℝ) ^ p ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < C) p)
  have hCK : C ≤ K C :=
    (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
  have hK : 2 ≤ K C := by omega
  have hk : (K C : ℝ) ≠ 0 := by
    exact_mod_cast (show K C ≠ 0 by omega)
  have hkm1 : (K C : ℝ) - 1 ≠ 0 := by
    have hKreal : (1 : ℝ) < (K C : ℝ) := by
      exact_mod_cast (show 1 < K C by omega)
    linarith
  dsimp [a, K]
  field_simp [hc, hcp, hk, hkm1]

end
end NRRGProportionalCutoff
