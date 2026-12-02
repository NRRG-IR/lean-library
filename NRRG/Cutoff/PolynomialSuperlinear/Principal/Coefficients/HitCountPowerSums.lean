import NRRG.Cutoff.PolynomialSuperlinear.Principal.Conditional.Boundary

/-!
# Uniform hit-count power sums

Exact first and second factorial moments of the uniform distribution
on the natural numbers `0, ..., C`. These identities are independent
of the rank cutoff and of the NRRG exponent.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The unnormalized first hit-count moment. -/
theorem hitCount_sum_first (C : ℕ) :
    (∑ m ∈ Finset.range (C + 1), (m : ℝ)) =
      (C : ℝ) * ((C : ℝ) + 1) / 2 := by
  induction C with
  | zero => norm_num
  | succ C ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- The unnormalized second factorial hit-count moment. -/
theorem hitCount_sum_factorial_two (C : ℕ) :
    (∑ m ∈ Finset.range (C + 1), (m : ℝ) * ((m : ℝ) - 1)) =
      (C : ℝ) * ((C : ℝ) + 1) * ((C : ℝ) - 1) / 3 := by
  induction C with
  | zero => norm_num
  | succ C ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- The uniform hit-count distribution has mean `C / 2`. -/
theorem hitCount_uniform_mean (C : ℕ) :
    (∑ m ∈ Finset.range (C + 1), (m : ℝ)) / ((C : ℝ) + 1) =
      (C : ℝ) / 2 := by
  rw [hitCount_sum_first]
  have h : (C : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The uniform second factorial moment is `C(C-1)/3`. -/
theorem hitCount_uniform_factorial_two (C : ℕ) :
    (∑ m ∈ Finset.range (C + 1),
        (m : ℝ) * ((m : ℝ) - 1)) / ((C : ℝ) + 1) =
      (C : ℝ) * ((C : ℝ) - 1) / 3 := by
  rw [hitCount_sum_factorial_two]
  have h : (C : ℝ) + 1 ≠ 0 := by positivity
  field_simp

end
end NRRGProportionalCutoff
