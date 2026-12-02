import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.CoefficientExact

/-!
# Unconditional polynomial bound for the three-support sampling coefficient

The argument separates the numerator and denominator polynomial inequalities.
No axioms or `sorry` are introduced.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The numerator of the closed coefficient is bounded by the cube. -/
private theorem three_numerator_le_cube (C : ℕ) :
    (C : ℝ) * ((C : ℝ) - 1) * ((C : ℝ) - 2) ≤ (C : ℝ) ^ 3 := by
  let c : ℝ := C
  have hc : 0 ≤ c := Nat.cast_nonneg C
  have h : 0 ≤ c * (3 * c - 2) := by
    by_cases hsmall : C = 0
    · subst C
      norm_num [c]
    · have hc1 : 1 ≤ c := by
        change (1 : ℝ) ≤ (C : ℝ)
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hsmall)
      exact mul_nonneg hc (by linarith : 0 ≤ 3 * c - 2)
  change c * (c - 1) * (c - 2) ≤ c ^ 3
  nlinarith

/-- A denominator estimate valid at every cutoff `K ≥ 3`. -/
private theorem three_denominator_eighth (K : ℕ) (hK : 3 ≤ K) :
    (K : ℝ) ^ 3 ≤
      8 * ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 2)) := by
  have hk : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have ht : 0 ≤ (K : ℝ) - 3 := by linarith
  calc
    (K : ℝ) ^ 3 ≤
        (K : ℝ) ^ 3 +
          (7 * ((K : ℝ) - 3) ^ 3 +
            39 * ((K : ℝ) - 3) ^ 2 +
            61 * ((K : ℝ) - 3) + 21) := by
              nlinarith [pow_nonneg ht 3, sq_nonneg ((K : ℝ) - 3)]
    _ = 8 * ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 2)) := by ring

/-- The three-rank sampling coefficient is at most `2 C³ / K³`. -/
theorem apThreeRankSamplingCoefficient_le_two_cubed_ratio
    (C K : ℕ) (hK : 3 ≤ K) :
    apThreeRankSamplingCoefficient C K ≤
      2 * (C : ℝ) ^ 3 / (K : ℝ) ^ 3 := by
  have hk : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hk1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have hh : (3 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hk2 : (0 : ℝ) < (K : ℝ) - 2 := by
    have hh : (3 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hden : 0 < 4 * ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 2)) := by
    positivity
  have hnum := three_numerator_le_cube C
  have hlarge := three_denominator_eighth K hK
  rw [apThreeRankSamplingCoefficient_closed C K hK]
  apply (div_le_div_iff₀ hden (pow_pos hk 3)).2
  have hc : 0 ≤ (C : ℝ) ^ 3 := by positivity
  have hleft := mul_le_mul_of_nonneg_right hnum (pow_nonneg (le_of_lt hk) 3)
  have hright := mul_le_mul_of_nonneg_left hlarge hc
  nlinarith

end
end NRRGProportionalCutoff
