import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.PolynomialHarmonicDeficit
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.EnergyBound

/-!
# Finite harmonic concentration bounds

The harmonic energy ratio H_K(2s) / H_K(s)^2 is well-defined and lies
in (0,1] for every nonempty cutoff K and every real exponent s.
The first rank provides a uniform lower bound for both harmonic sums.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The first rank contributes exactly one to every nonempty harmonic sum. -/
theorem principal_harmonic_one_le (K : ℕ) (s : ℝ) (hK : 1 ≤ K) :
    1 ≤ harmonic K s := by
  have hzero : (0 : ℕ) < K := by omega
  have hfirst : rank (⟨0, hzero⟩ : Fin K) ^ (-s) = 1 := by
    have hrank : rank (⟨0, hzero⟩ : Fin K) = 1 := by
      unfold rank
      norm_num
    rw [hrank]
    simp
  calc
    (1 : ℝ) = rank (⟨0, hzero⟩ : Fin K) ^ (-s) := hfirst.symm
    _ ≤ harmonic K s := principal_rank_weight_le_harmonic ⟨0, hzero⟩ s

/-- The harmonic energy is strictly positive at any nonempty cutoff. -/
theorem principal_harmonic_pos (K : ℕ) (s : ℝ) (hK : 1 ≤ K) :
    0 < harmonic K s := by
  linarith [principal_harmonic_one_le K s hK]

/-- The harmonic concentration quotient lies between zero and one. -/
theorem principal_harmonic_concentration_bounds
    (K : ℕ) (s : ℝ) (hK : 1 ≤ K) :
    0 < harmonic K (2 * s) / (harmonic K s) ^ 2 ∧
      harmonic K (2 * s) / (harmonic K s) ^ 2 ≤ 1 := by
  have hnum : 0 < harmonic K (2 * s) :=
    principal_harmonic_pos K (2 * s) hK
  have hden : 0 < (harmonic K s) ^ 2 :=
    sq_pos_of_pos (principal_harmonic_pos K s hK)
  constructor
  · exact div_pos hnum hden
  · exact (div_le_one hden).2 (principal_harmonic_double_le_square K s)

/-- A quantitative positive lower bound for the concentration quotient. -/
theorem principal_harmonic_concentration_lower
    (K : ℕ) (s : ℝ) (hK : 1 ≤ K) :
    1 / (harmonic K s) ^ 2 ≤
      harmonic K (2 * s) / (harmonic K s) ^ 2 := by
  have hden : 0 < (harmonic K s) ^ 2 :=
    sq_pos_of_pos (principal_harmonic_pos K s hK)
  have hone : 1 ≤ harmonic K (2 * s) :=
    principal_harmonic_one_le K (2 * s) hK
  exact (div_le_div_iff₀ hden hden).2 (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hone) (le_of_lt hden)])

end
end NRRGProportionalCutoff
