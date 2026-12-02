import NRRG.Cutoff.PolynomialSuperlinear.Principal.Sampling.InverseCutoffRatio

/-!
# Pure polynomial-scale asymptotics of the off-diagonal coefficient

The second-order off-diagonal coefficient is normalized by the exact
polynomial density `C / C^p`, rather than the rounded density `C / K_C`.
The result is a limit of `1/3` for every `p > 1`.
-/

namespace NRRGProportionalCutoff

open Filter
noncomputable section

/-- The normalized off-diagonal coefficient remains asymptotically `1/3`
when the ceiling cutoff is replaced by its underlying real power. -/
theorem polynomial_offDiagonal_polynomial_density_tendsto_third
    (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ =>
      ((((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
            ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))) /
        (((C : ℝ) / ((C : ℝ) ^ p)) ^ 2)))
      atTop (nhds (1 / 3 : ℝ)) := by
  let K : ℕ → ℕ := fun C => Nat.ceil ((C : ℝ) ^ p)
  let b : ℕ → ℝ := fun C =>
    ((C : ℝ) * ((C : ℝ) - 1)) /
      (3 * (K C : ℝ) * ((K C : ℝ) - 1))
  have hcoeff : Tendsto (fun C : ℕ =>
      b C / (((C : ℝ) / (K C : ℝ)) ^ 2))
      atTop (nhds (1 / 3 : ℝ)) :=
    polynomial_offDiagonal_coefficient_second_order_tendsto_third p hp
  have hcutoff : Tendsto (fun C : ℕ =>
      (((C : ℝ) ^ p / (K C : ℝ)) ^ 2))
      atTop (nhds (1 : ℝ)) :=
    polynomial_power_div_cutoff_sq_tendsto_one p (by linarith)
  have hprod : Tendsto (fun C : ℕ =>
      (b C / (((C : ℝ) / (K C : ℝ)) ^ 2)) *
        (((C : ℝ) ^ p / (K C : ℝ)) ^ 2))
      atTop (nhds (1 / 3 : ℝ)) := by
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
  dsimp [b, K]
  field_simp [hc, hcp, hk, hkm1]

end
end NRRGProportionalCutoff
