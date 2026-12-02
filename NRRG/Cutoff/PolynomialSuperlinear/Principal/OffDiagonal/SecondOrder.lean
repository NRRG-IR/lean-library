import NRRG.Cutoff.PolynomialSuperlinear.Principal.Coefficients.CoefficientAsymptotics

/-!
# Second-order normalization of the off-diagonal coefficient

The off-diagonal pair coefficient has the sharper asymptotic scale
`(C / K_C)^2`, with limiting multiplier `1/3`.
-/

namespace NRRGProportionalCutoff

open Filter
noncomputable section

/-- An exact factorial-ratio identity, valid away from zero denominators. -/
theorem principal_offDiagonal_second_order_identity (C K : ℕ)
    (hC : 1 ≤ C) (hK : 2 ≤ K) :
    ((((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (K : ℝ) * ((K : ℝ) - 1))) /
      (((C : ℝ) / (K : ℝ)) ^ 2)) =
      (1 / 3 : ℝ) *
        ((1 - 1 / (C : ℝ)) / (1 - 1 / (K : ℝ))) := by
  have hc : (C : ℝ) ≠ 0 := by
    exact_mod_cast (show C ≠ 0 by omega)
  have hk : (K : ℝ) ≠ 0 := by
    exact_mod_cast (show K ≠ 0 by omega)
  have hkm1 : (K : ℝ) - 1 ≠ 0 := by
    have hh : (1 : ℝ) < (K : ℝ) := by
      exact_mod_cast (show 1 < K by omega)
    linarith
  field_simp [hc, hk, hkm1]

/-- The reciprocal of the integer cutoff vanishes under superlinear growth. -/
theorem polynomial_superlinear_cutoff_inverse_tendsto_zero
    (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ => 1 / (Nat.ceil ((C : ℝ) ^ p) : ℝ))
      atTop (nhds 0) := by
  have hnat : Tendsto (fun C : ℕ => 1 / (C : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Filter.Tendsto.squeeze' tendsto_const_nhds hnat
  · filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
    have hCK := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
    have hc : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
    have hk : (C : ℝ) ≤ (Nat.ceil ((C : ℝ) ^ p) : ℝ) := by
      exact_mod_cast hCK
    exact one_div_le_one_div_of_le hc hk

/-- The second-order normalized off-diagonal coefficient tends to one third. -/
theorem polynomial_offDiagonal_coefficient_second_order_tendsto_third
    (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ =>
      ((((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
            ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))) /
        (((C : ℝ) / (Nat.ceil ((C : ℝ) ^ p) : ℝ)) ^ 2)))
      atTop (nhds (1 / 3 : ℝ)) := by
  have hC : Tendsto (fun C : ℕ => 1 / (C : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hK := polynomial_superlinear_cutoff_inverse_tendsto_zero p hp
  have hnum : Tendsto (fun C : ℕ => 1 - 1 / (C : ℝ))
      atTop (nhds (1 : ℝ)) := by
    simpa using (tendsto_const_nhds.sub hC :
      Tendsto (fun C : ℕ => 1 - 1 / (C : ℝ)) atTop (nhds (1 - 0 : ℝ)))
  have hden : Tendsto
      (fun C : ℕ => 1 - 1 / (Nat.ceil ((C : ℝ) ^ p) : ℝ))
      atTop (nhds (1 : ℝ)) := by
    simpa using (tendsto_const_nhds.sub hK :
      Tendsto (fun C : ℕ =>
        1 - 1 / (Nat.ceil ((C : ℝ) ^ p) : ℝ))
        atTop (nhds (1 - 0 : ℝ)))
  have hratio := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
  have hlim : Tendsto (fun C : ℕ =>
      (1 / 3 : ℝ) *
        ((1 - 1 / (C : ℝ)) /
          (1 - 1 / (Nat.ceil ((C : ℝ) ^ p) : ℝ))))
      atTop (nhds (1 / 3 : ℝ)) := by
    convert hratio.const_mul (1 / 3 : ℝ) using 1; norm_num
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
  have hCK := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
  have hK : 2 ≤ Nat.ceil ((C : ℝ) ^ p) := by omega
  exact (principal_offDiagonal_second_order_identity C _ (by omega) hK).symm

end
end NRRGProportionalCutoff
