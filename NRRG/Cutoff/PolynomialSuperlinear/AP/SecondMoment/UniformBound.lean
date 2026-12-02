import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.HarmonicUpperBound

/-!
# Uniform conditional AP second-moment estimate

For `m ≤ C ≤ K`, replace every occurrence of the sampled hit count in
`conditional_ap_square_le_simple_harmonics` by the benchmark capacity `C`.
This is a finite estimate, not the desired sharp asymptotic theorem.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- A uniform (in `m`) bound on the conditional AP second moment.
The harmonic sums are deliberately retained, to avoid prematurely choosing
an asymptotic estimate. -/
theorem conditional_ap_square_le_uniform_harmonics {C K m : ℕ}
    (hC : 0 < C) (hk : 1 < K) (hmC : m ≤ C) (hCK : C ≤ K) :
    maskMean K m (fun R => (ap C R) ^ 2) ≤
      (((C : ℝ) / K) ^ 2) *
          (∑ r : Fin K, 1 / rank r) ^ 2 +
        2 * ((C : ℝ) / K) *
          (∑ r : Fin K, (1 / rank r) ^ 2) := by
  have hmK : m ≤ K := le_trans hmC hCK
  have hbase := conditional_ap_square_le_simple_harmonics hC hk hmK
  let H : ℝ := ∑ r : Fin K, 1 / rank r
  let Q : ℝ := ∑ r : Fin K, (1 / rank r) ^ 2
  have hH : 0 ≤ H := by
    dsimp [H]
    apply Finset.sum_nonneg
    intro r hr
    have hrank : 0 < rank r := by
      unfold rank
      positivity
    exact div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hrank)
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    apply Finset.sum_nonneg
    intro r hr
    exact sq_nonneg _
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hmreal : (m : ℝ) ≤ C := by exact_mod_cast hmC
  have hmnonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmc : (m : ℝ) / C ≤ 1 := (div_le_one hCpos).2 hmreal
  have hmk : (m : ℝ) / K ≤ (C : ℝ) / K :=
    (div_le_div_of_nonneg_right hmreal (le_of_lt hKpos))
  have hmk0 : 0 ≤ (m : ℝ) / K := div_nonneg hmnonneg (le_of_lt hKpos)
  have hck0 : 0 ≤ (C : ℝ) / K := div_nonneg (le_of_lt hCpos) (le_of_lt hKpos)
  have hmc0 : 0 ≤ (m : ℝ) / C := div_nonneg hmnonneg (le_of_lt hCpos)
  have hsq : ((m : ℝ) / C) ^ 2 ≤ 1 := by nlinarith
  have hmean : (((m : ℝ) / K) * H) ^ 2 ≤ (((C : ℝ) / K) * H) ^ 2 := by
    have hprod : (m : ℝ) / K * H ≤ (C : ℝ) / K * H :=
      mul_le_mul_of_nonneg_right hmk hH
    nlinarith [mul_nonneg hmk0 hH, mul_nonneg hck0 hH]
  have hvar : 2 * ((m : ℝ) / K) * Q ≤ 2 * ((C : ℝ) / K) * Q := by
    have hh := mul_le_mul_of_nonneg_right hmk hQ
    nlinarith
  have hinner : (((m : ℝ) / K) * H) ^ 2 + 2 * ((m : ℝ) / K) * Q ≤
      (((C : ℝ) / K) * H) ^ 2 + 2 * ((C : ℝ) / K) * Q := by
    linarith
  have hinner0 : 0 ≤ (((m : ℝ) / K) * H) ^ 2 + 2 * ((m : ℝ) / K) * Q := by
    have hvar0 : 0 ≤ ((m : ℝ) / K) * Q := mul_nonneg hmk0 hQ
    nlinarith [sq_nonneg (((m : ℝ) / K) * H)]
  have hbound : ((m : ℝ) / C) ^ 2 *
      ((((m : ℝ) / K) * H) ^ 2 + 2 * ((m : ℝ) / K) * Q) ≤
      (((C : ℝ) / K) * H) ^ 2 + 2 * ((C : ℝ) / K) * Q := by
    calc
      _ ≤ 1 * ((((m : ℝ) / K) * H) ^ 2 + 2 * ((m : ℝ) / K) * Q) :=
        mul_le_mul_of_nonneg_right hsq hinner0
      _ ≤ _ := by simpa using hinner
  have hrew :
      (((C : ℝ) / K) * H) ^ 2 + 2 * ((C : ℝ) / K) * Q =
        ((C : ℝ) / K) ^ 2 * H ^ 2 + 2 * ((C : ℝ) / K) * Q := by ring
  change maskMean K m (fun R => (ap C R) ^ 2) ≤
    ((m : ℝ) / C) ^ 2 *
      ((((m : ℝ) / K) * H) ^ 2 + 2 * ((m : ℝ) / K) * Q) at hbase
  rw [← hrew]
  exact le_trans hbase hbound

end
end NRRGProportionalCutoff
