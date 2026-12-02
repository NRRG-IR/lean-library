import NRRG.Cutoff.PolynomialSuperlinear.Principal.Conditional.Moment

/-!
# Diagonal and off-diagonal inclusion coefficients

Under uniform sampling of `m` ranks among `K`, the ordered-pair
coefficient appearing in the exact conditional NRRG second moment
is determined solely by whether the ranks coincide.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- A repeated rank has the one-point inclusion coefficient. -/
theorem pair_inclusion_coefficient_diagonal (K m : ℕ) (r : Fin K) :
    ((m.choose ({r, r} : Finset (Fin K)).card : ℝ) /
        (K.choose ({r, r} : Finset (Fin K)).card : ℝ)) =
      (m : ℝ) / K := by
  simp

/-- Distinct ranks have the two-point inclusion coefficient. -/
theorem pair_inclusion_coefficient_offDiagonal (K m : ℕ)
    (r t : Fin K) (hrt : r ≠ t) :
    ((m.choose ({r, t} : Finset (Fin K)).card : ℝ) /
        (K.choose ({r, t} : Finset (Fin K)).card : ℝ)) =
      (m.choose 2 : ℝ) / (K.choose 2 : ℝ) := by
  simp [hrt]

/-- The complete two-point coefficient is a diagonal correction plus
    the uniform distinct-pair coefficient. -/
theorem pair_inclusion_coefficient_split (K m : ℕ)
    (r t : Fin K) :
    ((m.choose ({r, t} : Finset (Fin K)).card : ℝ) /
        (K.choose ({r, t} : Finset (Fin K)).card : ℝ)) =
      (if r = t then
        (m : ℝ) / K - (m.choose 2 : ℝ) / (K.choose 2 : ℝ)
       else 0) + (m.choose 2 : ℝ) / (K.choose 2 : ℝ) := by
  by_cases h : r = t
  · subst t
    rw [pair_inclusion_coefficient_diagonal]
    simp
  · rw [pair_inclusion_coefficient_offDiagonal K m r t h]
    simp [h]

end
end NRRGProportionalCutoff
