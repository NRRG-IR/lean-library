import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.Concentration

/-!
# Exact concentration factorization of the principal second moment

For nonempty head and feasible universe, the finite second moment factors
into a harmonic mass-amplification ratio and a concentration-adjusted
sampling coefficient. This isolates the harmonic concentration quotient
without invoking asymptotic approximations.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Exact finite-cutoff factorization of the principal second moment
through the harmonic concentration quotient. -/
theorem benchmarkNRRGSecondMoment_concentration_factorization
    (C K : ℕ) (s : ℝ) (hC : 1 ≤ C)
    (hK : 2 ≤ K) (hCK : C ≤ K) :
    benchmarkNRRGSecondMoment C K s =
      ((harmonic K s) / (harmonic C s)) ^ 2 *
        (((C : ℝ) * ((C : ℝ) - 1)) /
            (3 * (K : ℝ) * ((K : ℝ) - 1)) +
          (((C : ℝ) / (2 * (K : ℝ))) -
            ((C : ℝ) * ((C : ℝ) - 1)) /
              (3 * (K : ℝ) * ((K : ℝ) - 1))) *
            (harmonic K (2 * s) / (harmonic K s) ^ 2)) := by
  have hmass : harmonic K s ≠ 0 :=
    ne_of_gt (principal_harmonic_pos K s (by omega))
  rw [benchmarkNRRGSecondMoment_harmonic_closed C K s hK hCK]
  field_simp [hmass]
  ring

/-- The concentration factor is strictly positive for nonempty heads.
This gives a positive dimensionless multiplier in the exact factorization. -/
theorem principal_concentration_adjustment_pos
    (C K : ℕ) (s : ℝ) (hC : 1 ≤ C)
    (hK : 2 ≤ K) (hCK : C ≤ K) :
    0 < (((C : ℝ) * ((C : ℝ) - 1)) /
            (3 * (K : ℝ) * ((K : ℝ) - 1)) +
          (((C : ℝ) / (2 * (K : ℝ))) -
            ((C : ℝ) * ((C : ℝ) - 1)) /
              (3 * (K : ℝ) * ((K : ℝ) - 1))) *
            (harmonic K (2 * s) / (harmonic K s) ^ 2)) := by
  have ha := principal_diagonal_coefficient_lower_bound C K hK hCK
  have hCpos : (0 : ℝ) < C := Nat.cast_pos.mpr (by omega)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hbase : 0 < (C : ℝ) / (6 * (K : ℝ)) := by positivity
  have hcoef : 0 < (C : ℝ) / (2 * (K : ℝ)) -
      ((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (K : ℝ) * ((K : ℝ) - 1)) := lt_of_lt_of_le hbase ha
  have hb := principal_offDiagonal_coefficient_nonneg C K hK
  have hq := (principal_harmonic_concentration_bounds K s (by omega)).1
  exact add_pos_of_nonneg_of_pos hb (mul_pos hcoef hq)

end
end NRRGProportionalCutoff
