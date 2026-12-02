import NRRG.Calibration.Feasible.Uniform.Risk

/-! Collection I — Phase III.5F.4B.4A: finite concentration coercivity. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

/-- A discrete integral bound for the reciprocal square-root kernel. -/
theorem feasibleInverseSqrt_sum_le (n : ℕ) :
    (∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1)) ≤
      2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hb : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hd := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
    have he := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
    have hf : 1 / Real.sqrt ((n : ℝ) + 1) ≤
        2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) := by
      apply (div_le_iff₀ hb).2
      nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ))]
    linarith

/-- Prefix Cauchy bounds control the compensation kernel by concentration. -/
theorem feasiblePrefixCompensation_le (n : ℕ) (P : ℕ → ℝ) (q : ℝ)
    (hP : ∀ i ∈ Finset.range n,
      P i ≤ Real.sqrt ((i : ℝ) + 1) * Real.sqrt q) :
    (∑ i ∈ Finset.range n, P i / ((i : ℝ) + 1)) ≤
      2 * Real.sqrt (n : ℝ) * Real.sqrt q := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, (1 / Real.sqrt ((i : ℝ) + 1)) * Real.sqrt q := by
      apply Finset.sum_le_sum
      intro i hi
      have hp : 0 < (i : ℝ) + 1 := by positivity
      have hs : 0 < Real.sqrt ((i : ℝ) + 1) := Real.sqrt_pos.2 hp
      have he : Real.sqrt ((i : ℝ) + 1) * Real.sqrt q / ((i : ℝ) + 1) =
          (1 / Real.sqrt ((i : ℝ) + 1)) * Real.sqrt q := by
        calc
          _ = Real.sqrt ((i : ℝ) + 1) * Real.sqrt q /
              (Real.sqrt ((i : ℝ) + 1))^2 := by rw [Real.sq_sqrt hp.le]
          _ = _ := by field_simp [hs.ne']
      rw [← he]
      exact div_le_div_of_nonneg_right (hP i hi) hp.le
    _ = (∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1)) * Real.sqrt q := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (feasibleInverseSqrt_sum_le n) (Real.sqrt_nonneg q)

/-- A bounded antagonist sublevel forces bounded concentration. -/
theorem feasibleConcentration_le_of_sublevel {Q B M : ℝ}
    (hQ : 0 ≤ Q) (hB : B ≤ 2 * Real.sqrt Q) (hM : Q - B ≤ M) :
    Q ≤ 2 * M + 4 := by
  have hs := Real.sq_sqrt hQ
  nlinarith [sq_nonneg (Real.sqrt Q - 2)]

end
end NRRGProportionalCutoff
