import NRRG.Cutoff.PolynomialSuperlinear.Principal.Sampling.ShiftedSamplingDensity

/-!
# Asymptotic diagonal and off-diagonal pair coefficients

For a superlinear polynomial cutoff, the diagonal coefficient is
asymptotically half the sampling density, while the off-diagonal
coefficient is negligible on that scale. The statements use normalized
coefficients directly, avoiding division by a potentially zero density.
-/

namespace NRRGProportionalCutoff

open Filter
noncomputable section

/-- The normalized off-diagonal coefficient is one third of the shifted density. -/
theorem principal_offDiagonal_normalized_identity (C K : ℕ)
    (hC : 1 ≤ C) (hK : 2 ≤ K) :
    (((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (K : ℝ) * ((K : ℝ) - 1))) /
        ((C : ℝ) / (K : ℝ)) =
      (1 / 3 : ℝ) * (((C : ℝ) - 1) / ((K : ℝ) - 1)) := by
  have hc : (C : ℝ) ≠ 0 := by
    exact_mod_cast (show C ≠ 0 by omega)
  have hk : (K : ℝ) ≠ 0 := by
    exact_mod_cast (show K ≠ 0 by omega)
  have hkm1 : (K : ℝ) - 1 ≠ 0 := by
    have hh : (1 : ℝ) < (K : ℝ) := by
      exact_mod_cast (show 1 < K by omega)
    linarith
  field_simp [hc, hk, hkm1]

/-- The normalized diagonal coefficient equals one half minus one third
of the shifted density. -/
theorem principal_diagonal_normalized_identity (C K : ℕ)
    (hC : 1 ≤ C) (hK : 2 ≤ K) :
    (((C : ℝ) / (2 * (K : ℝ)) -
        ((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * (K : ℝ) * ((K : ℝ) - 1)))) /
        ((C : ℝ) / (K : ℝ)) =
      (1 / 2 : ℝ) - (1 / 3 : ℝ) *
        (((C : ℝ) - 1) / ((K : ℝ) - 1)) := by
  have hc : (C : ℝ) ≠ 0 := by
    exact_mod_cast (show C ≠ 0 by omega)
  have hk : (K : ℝ) ≠ 0 := by
    exact_mod_cast (show K ≠ 0 by omega)
  have hkm1 : (K : ℝ) - 1 ≠ 0 := by
    have hh : (1 : ℝ) < (K : ℝ) := by
      exact_mod_cast (show 1 < K by omega)
    linarith
  field_simp [hc, hk, hkm1]

set_option maxHeartbeats 2000000 in
-- Retain the existing budget for the off-diagonal asymptotic proof.
/-- The off-diagonal pair coefficient is negligible relative to C/K. -/
theorem polynomial_offDiagonal_coefficient_normalized_tendsto_zero
    (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ =>
      (((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
          ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))) /
        ((C : ℝ) / (Nat.ceil ((C : ℝ) ^ p) : ℝ)))
      atTop (nhds 0) := by
  have hbase :=
    polynomial_superlinear_shifted_sampling_density_tendsto_zero p hp
  have hlim := hbase.const_mul (1 / 3 : ℝ)
  have hlim' : Tendsto (fun C : ℕ =>
      (1 / 3 : ℝ) *
        (((C : ℝ) - 1) /
          ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))) atTop (nhds 0) := by
    simpa using hlim
  have heq : (fun C : ℕ =>
      (1 / 3 : ℝ) *
        (((C : ℝ) - 1) / ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1)))
      =ᶠ[atTop] (fun C : ℕ =>
        (((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
            ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))) /
          ((C : ℝ) / (Nat.ceil ((C : ℝ) ^ p) : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
    have hCK := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
    have hK : 2 ≤ Nat.ceil ((C : ℝ) ^ p) := by omega
    exact (principal_offDiagonal_normalized_identity C _ (by omega) hK).symm
  exact Filter.Tendsto.congr' heq hlim' 

set_option maxHeartbeats 2000000 in
-- Retain the existing budget for the diagonal asymptotic proof.
/-- The diagonal pair coefficient is asymptotically C/(2K). -/
theorem polynomial_diagonal_coefficient_normalized_tendsto_half
    (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ =>
      (((C : ℝ) / (2 * (Nat.ceil ((C : ℝ) ^ p) : ℝ)) -
        ((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
            ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1)))) /
        ((C : ℝ) / (Nat.ceil ((C : ℝ) ^ p) : ℝ)))
      atTop (nhds (1 / 2 : ℝ)) := by
  have hbase :=
    polynomial_superlinear_shifted_sampling_density_tendsto_zero p hp
  have hlim := hbase.const_mul (1 / 3 : ℝ)
  have hlim' : Tendsto (fun C : ℕ =>
      (1 / 2 : ℝ) - (1 / 3 : ℝ) *
        (((C : ℝ) - 1) /
          ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1)))
      atTop (nhds (1 / 2 : ℝ)) := by
    have hconst : Tendsto (fun _ : ℕ => (1 / 2 : ℝ))
        atTop (nhds (1 / 2 : ℝ)) := tendsto_const_nhds
    simpa only [mul_zero, sub_zero] using hconst.sub hlim
  have heq : (fun C : ℕ =>
      (1 / 2 : ℝ) - (1 / 3 : ℝ) *
        (((C : ℝ) - 1) / ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1)))
      =ᶠ[atTop] (fun C : ℕ =>
        (((C : ℝ) / (2 * (Nat.ceil ((C : ℝ) ^ p) : ℝ)) -
          ((C : ℝ) * ((C : ℝ) - 1)) /
            (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
              ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1)))) /
          ((C : ℝ) / (Nat.ceil ((C : ℝ) ^ p) : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
    have hCK := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
    have hK : 2 ≤ Nat.ceil ((C : ℝ) ^ p) := by omega
    exact (principal_diagonal_normalized_identity C _ (by omega) hK).symm
  exact Filter.Tendsto.congr' heq hlim' 

end
end NRRGProportionalCutoff
