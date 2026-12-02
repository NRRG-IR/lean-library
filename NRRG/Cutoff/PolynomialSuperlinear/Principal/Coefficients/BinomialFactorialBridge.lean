import NRRG.Cutoff.PolynomialSuperlinear.Principal.Coefficients.HitCountCoefficientAverages
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Conditional.HarmonicReduction

/-!
# Binomial-to-factorial bridge for pair inclusion

For K ≥ 2, the ratio of two-element binomial coefficients is the
ordered-distinct-pair inclusion probability.  This connects the
conditional harmonic formula to the already established hit-count averages.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The two-element binomial ratio is the ordered-pair factorial ratio. -/
theorem pair_choose_ratio_eq_factorial (K m : ℕ) (hK : 2 ≤ K) :
    (m.choose 2 : ℝ) / (K.choose 2 : ℝ) =
      ((m : ℝ) * ((m : ℝ) - 1)) /
        ((K : ℝ) * ((K : ℝ) - 1)) := by
  have cast_choose_two (n : ℕ) :
      (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    cases n with
    | zero => norm_num
    | succ n =>
      have h := Nat.add_one_mul_choose_eq n 1
      simp only [Nat.choose_one_right] at h
      have h' : ((n + 1 : ℕ) : ℝ) * (n : ℝ) =
          ((n + 1).choose 2 : ℝ) * 2 := by
        exact_mod_cast h
      rw [Nat.cast_add, Nat.cast_one] at *
      nlinarith
  have hK0 : (K : ℝ) ≠ 0 := by
    exact_mod_cast (show K ≠ 0 by omega)
  have hK1 : (K : ℝ) - 1 ≠ 0 := by
    have hk : (1 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    linarith
  rw [cast_choose_two m, cast_choose_two K]
  field_simp [hK0, hK1]

/-- Replace the binomial coefficient in the exact conditional moment. -/
theorem maskMean_nrrg_sq_factorial_reduction (C K m : ℕ) (s : ℝ)
    (hm : m ≤ K) (hK : 2 ≤ K) :
    maskMean K m (fun R => (nrrg C s R) ^ 2) =
      (((m : ℝ) / K -
          ((m : ℝ) * ((m : ℝ) - 1)) /
            ((K : ℝ) * ((K : ℝ) - 1))) *
          (∑ r : Fin K, (rank r ^ (-s)) ^ 2) +
        (((m : ℝ) * ((m : ℝ) - 1)) /
            ((K : ℝ) * ((K : ℝ) - 1))) *
          (harmonic K s) ^ 2) /
        (harmonic (min C K) s) ^ 2 := by
  rw [maskMean_nrrg_sq_harmonic_reduction C K m s hm]
  rw [pair_choose_ratio_eq_factorial K m hK]

end
end NRRGProportionalCutoff
