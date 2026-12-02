import NRRG.Cutoff.PolynomialSuperlinear.Principal.Asymptotics.VanishingCriterion

/-!
# Quantitative ceiling bounds for polynomial rank cutoffs

The integer rank cutoff differs from the real power by less than one.
These exact bounds are the starting point for asymptotic comparison of
harmonic sums at `⌈C ^ p⌉₊` and at the unrounded polynomial scale.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The polynomial cutoff lies between its real scale and that scale plus one. -/
theorem polynomial_cutoff_real_sandwich (p : ℝ) (C : ℕ) :
    (C : ℝ) ^ p ≤ (Nat.ceil ((C : ℝ) ^ p) : ℝ) ∧
      (Nat.ceil ((C : ℝ) ^ p) : ℝ) < (C : ℝ) ^ p + 1 := by
  constructor
  · exact Nat.le_ceil _
  · exact Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg C) p)

/-- The absolute ceiling error is nonnegative and strictly smaller than one. -/
theorem polynomial_cutoff_rounding_error (p : ℝ) (C : ℕ) :
    0 ≤ (Nat.ceil ((C : ℝ) ^ p) : ℝ) - (C : ℝ) ^ p ∧
      (Nat.ceil ((C : ℝ) ^ p) : ℝ) - (C : ℝ) ^ p < 1 := by
  obtain ⟨hlo, hhi⟩ := polynomial_cutoff_real_sandwich p C
  constructor <;> linarith

/-- Dividing the cutoff by its positive real scale bounds its relative error. -/
theorem polynomial_cutoff_relative_error (p : ℝ) (C : ℕ) (hC : 0 < C) :
    0 ≤ (Nat.ceil ((C : ℝ) ^ p) : ℝ) / (C : ℝ) ^ p - 1 ∧
      (Nat.ceil ((C : ℝ) ^ p) : ℝ) / (C : ℝ) ^ p - 1 <
        1 / (C : ℝ) ^ p := by
  have hbase : 0 < (C : ℝ) := by exact_mod_cast hC
  have hpow : 0 < (C : ℝ) ^ p := Real.rpow_pos_of_pos hbase _
  obtain ⟨hlo, hhi⟩ := polynomial_cutoff_rounding_error p C
  have hratio :
      (Nat.ceil ((C : ℝ) ^ p) : ℝ) / (C : ℝ) ^ p - 1 =
        ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - (C : ℝ) ^ p) /
          (C : ℝ) ^ p := by
    field_simp [ne_of_gt hpow]
  rw [hratio]
  constructor
  · exact div_nonneg hlo (le_of_lt hpow)
  · exact div_lt_div_of_pos_right hhi hpow

end
end NRRGProportionalCutoff
