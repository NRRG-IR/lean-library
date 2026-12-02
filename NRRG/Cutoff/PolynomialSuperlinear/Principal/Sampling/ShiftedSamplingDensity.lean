import NRRG.Cutoff.PolynomialSuperlinear.Principal.Sampling.SparseCutoffRatio

/-!
# Shifted sampling density for superlinear polynomial cutoffs

The factorial pair coefficient depends on `(C-1)/(K-1)`, not merely
`C/K`.  This module proves that the shifted ratio also vanishes.
-/

namespace NRRGProportionalCutoff

open Filter
noncomputable section

/-- For `2 ≤ C ≤ K`, the shifted sampling density is bounded by twice
    the ordinary density. -/
theorem shifted_sampling_density_le_twice (C K : ℕ)
    (hC : 2 ≤ C) (hCK : C ≤ K) :
    (C : ℝ) / ((K : ℝ) - 1) - 1 / ((K : ℝ) - 1) ≤
      2 * ((C : ℝ) / (K : ℝ)) := by
  have hK : 2 ≤ K := le_trans hC hCK
  have hkpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hkm1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
    linarith
  have hcpos : (0 : ℝ) ≤ (C : ℝ) := by positivity
  have hk2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hbound : ((C : ℝ) - 1) / ((K : ℝ) - 1) ≤
      (2 * (C : ℝ)) / (K : ℝ) := by
    apply (div_le_div_iff₀ hkm1 hkpos).2
    nlinarith [mul_nonneg hcpos (sub_nonneg.mpr hk2)]
  convert hbound using 1 <;> ring


/-- The factorially shifted ratio `(C-1)/(K_C-1)` tends to zero for
    every superlinear polynomial cutoff. -/
theorem polynomial_superlinear_shifted_sampling_density_tendsto_zero
    (p : ℝ) (hp : 1 < p) :
    Tendsto
      (fun C : ℕ =>
        ((C : ℝ) - 1) /
          ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))
      atTop (nhds 0) := by
  have hlim : Tendsto
      (fun C : ℕ =>
        ((C : ℝ) - 1) /
          ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))
      atTop (nhds (2 * (0 : ℝ))) := by
    apply Filter.Tendsto.squeeze' tendsto_const_nhds
      ((polynomial_superlinear_sampling_density_tendsto_zero p hp).const_mul 2)
    · filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
      have hCK := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
      have hk : 2 ≤ Nat.ceil ((C : ℝ) ^ p) := by omega
      have hden : (0 : ℝ) < (Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1 := by
        have : (1 : ℝ) < (Nat.ceil ((C : ℝ) ^ p) : ℝ) := by
          exact_mod_cast (show 1 < Nat.ceil ((C : ℝ) ^ p) by omega)
        linarith
      simpa only [mul_zero] using (show (0 : ℝ) ≤
          ((C : ℝ) - 1) / ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1) from by
        apply div_nonneg
        · have : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show 1 ≤ C by omega)
          linarith
        · exact le_of_lt hden)
    · filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
      have hCK := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
      have h := shifted_sampling_density_le_twice C
        (Nat.ceil ((C : ℝ) ^ p)) (by omega) hCK
      convert h using 1; ring
  simpa only [mul_zero] using hlim

end
end NRRGProportionalCutoff
