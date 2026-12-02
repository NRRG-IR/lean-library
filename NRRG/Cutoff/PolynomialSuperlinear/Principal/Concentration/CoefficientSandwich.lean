import NRRG.Cutoff.PolynomialSuperlinear.Principal.Concentration.Factorization

/-!
# Concentration-adjusted sampling coefficient: sharp finite bounds

The concentration quotient lies in (0,1]. The diagonal coefficient is
strictly positive, so the concentration-adjusted coefficient lies strictly
above the off-diagonal coefficient and at most at the total sampling mass.
This result is valid for arbitrary real exponents.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The concentration-adjusted coefficient is strictly larger than its
    off-diagonal component and bounded by the total sampling coefficient. -/
theorem principal_concentration_coefficient_sandwich
    (C K : ℕ) (s : ℝ) (hC : 1 ≤ C)
    (hK : 2 ≤ K) (hCK : C ≤ K) :
    (((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (K : ℝ) * ((K : ℝ) - 1))) <
      (((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * (K : ℝ) * ((K : ℝ) - 1)) +
        (((C : ℝ) / (2 * (K : ℝ))) -
          ((C : ℝ) * ((C : ℝ) - 1)) /
            (3 * (K : ℝ) * ((K : ℝ) - 1))) *
          (harmonic K (2 * s) / (harmonic K s) ^ 2)) ∧
      (((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * (K : ℝ) * ((K : ℝ) - 1)) +
        (((C : ℝ) / (2 * (K : ℝ))) -
          ((C : ℝ) * ((C : ℝ) - 1)) /
            (3 * (K : ℝ) * ((K : ℝ) - 1))) *
          (harmonic K (2 * s) / (harmonic K s) ^ 2)) ≤
      (C : ℝ) / (2 * (K : ℝ)) := by
  have ha := principal_diagonal_coefficient_lower_bound C K hK hCK
  have hCpos : (0 : ℝ) < C := Nat.cast_pos.mpr (by omega)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hbase : 0 < (C : ℝ) / (6 * (K : ℝ)) := by positivity
  have hcoef : 0 < (C : ℝ) / (2 * (K : ℝ)) -
      ((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (K : ℝ) * ((K : ℝ) - 1)) := lt_of_lt_of_le hbase ha
  have hq := principal_harmonic_concentration_bounds K s (by omega)
  constructor
  · have hm := mul_pos hcoef hq.1
    linarith
  · have hm := mul_le_mul_of_nonneg_left hq.2 (le_of_lt hcoef)
    nlinarith

end
end NRRGProportionalCutoff
