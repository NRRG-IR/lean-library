import NRRG.Cutoff.PolynomialSuperlinear.Principal.Asymptotics.UniformSubcanonicalDivergence

/-! # Uniform Supercanonical Divergence -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Reference lower envelope, independent of the moving exponent. -/
def principalSupercanonicalEnvelope (p b : ℝ) (C : ℕ) : ℝ :=
  (C : ℝ) ^ (p - 1 / p) *
    (principalDiagonalPolynomialCoeff p C / harmonic C b ^ 2)

/-- The diagonal antagonist dominates the reference envelope. -/
theorem principal_supercanonical_envelope_le_diagonal
    (p b : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (C : ℕ)
    (hC : 4 ≤ C) (hb : b ≤ s C) :
    principalSupercanonicalEnvelope p b C ≤ polynomialPrincipalDiagonal p s C := by
  let K : ℕ := Nat.ceil ((C : ℝ) ^ p)
  have hCK : C ≤ K := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
  have hK : 2 ≤ K := by omega
  have ha : 0 ≤ principalDiagonalPolynomialCoeff p C := by
    change 0 ≤ (C : ℝ) / (2 * (K : ℝ)) -
      (C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))
    exact le_trans (by positivity) (principal_diagonal_coefficient_lower_bound C K hK hCK)
  have hspos := principal_harmonic_pos C (s C) (by omega)
  have hbpos := principal_harmonic_pos C b (by omega)
  have hh := principal_harmonic_antitone_exponent C b (s C) hb
  have hsq : harmonic C (s C) ^ 2 ≤ harmonic C b ^ 2 := by
    simpa only [pow_two] using mul_le_mul hh hh hspos.le hbpos.le
  have hn := principal_harmonic_one_le K (2 * s C) (by omega)
  have hnum : principalDiagonalPolynomialCoeff p C ≤
      principalDiagonalPolynomialCoeff p C * harmonic K (2 * s C) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hn ha
  have hdiv : principalDiagonalPolynomialCoeff p C / harmonic C b ^ 2 ≤
      (principalDiagonalPolynomialCoeff p C * harmonic K (2 * s C)) /
        harmonic C (s C) ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hbpos) (sq_pos_of_pos hspos)).2
    exact (mul_le_mul_of_nonneg_left hsq ha).trans
      (mul_le_mul_of_nonneg_right hnum (sq_nonneg _))
  have hm := mul_le_mul_of_nonneg_left hdiv
    (Real.rpow_nonneg (by positivity : 0 ≤ (C : ℝ)) (p - 1 / p))
  unfold principalSupercanonicalEnvelope
  change (C : ℝ) ^ (p - 1 / p) *
    (principalDiagonalPolynomialCoeff p C / harmonic C b ^ 2) ≤
    (C : ℝ) ^ (p - 1 / p) *
      (principalDiagonalPolynomialCoeff p C * harmonic K (2 * s C)) /
        harmonic C (s C) ^ 2
  simpa only [mul_div_assoc] using hm

/-- Exact asymptotic normalization of the reference envelope's unscaled part. -/
theorem principal_supercanonical_envelope_normalized
    (p b : ℝ) (hp : 1 < p) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p + 1 - 2 * b) *
      (principalDiagonalPolynomialCoeff p C / harmonic C b ^ 2))
      atTop (𝓝 ((1 - b) ^ 2 / 2)) := by
  have ha : Tendsto (fun C : ℕ => principalDiagonalPolynomialCoeff p C /
      (C : ℝ) ^ (1 - p)) atTop (𝓝 (1 / 2)) := by
    simpa only [principalDiagonalPolynomialCoeff] using
      polynomial_diagonal_pure_power_tendsto_half p hp
  have hd := principal_harmonic_subcritical_asymptotic b hb0 hb1
  have hpos : 0 < 1 - b := by linarith
  have hne : (1 / (1 - b)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (div_pos (by norm_num) hpos))
  have hm := ha.div (hd.pow 2) hne
  have he : (1 / 2 : ℝ) / (1 / (1 - b)) ^ 2 = (1 - b) ^ 2 / 2 := by
    field_simp [ne_of_gt hpos]
  rw [he] at hm
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hh := principal_harmonic_pos C b hC
  change (principalDiagonalPolynomialCoeff p C / (C : ℝ) ^ (1 - p)) /
    (harmonic C b / (C : ℝ) ^ (1 - b)) ^ 2 = _
  have he : ((C : ℝ) ^ (1 - b)) ^ 2 =
      (C : ℝ) ^ (p + 1 - 2 * b) * (C : ℝ) ^ (1 - p) := by
    rw [pow_two, ← Real.rpow_add hc, ← Real.rpow_add hc]
    congr 1; ring
  rw [div_pow, he]
  generalize principalDiagonalPolynomialCoeff p C = a
  field_simp [ne_of_gt hh, ne_of_gt (Real.rpow_pos_of_pos hc (1 - p)),
    ne_of_gt (Real.rpow_pos_of_pos hc (p + 1 - 2 * b))]

/-- The reference envelope diverges strictly above canonical equilibrium. -/
theorem principal_supercanonical_envelope_divergence
    (p b : ℝ) (hp : 1 < p)
    (hb : principalCanonicalEquilibriumExponent p < b) (hb1 : b < 1) :
    Tendsto (principalSupercanonicalEnvelope p b) atTop atTop := by
  have hb2 := (principal_canonical_equilibrium_range p hp).1.trans hb
  exact principal_positive_limit_power_divergence
    (fun C => principalDiagonalPolynomialCoeff p C / harmonic C b ^ 2)
    (p + 1 - 2 * b) (p - 1 / p) ((1 - b) ^ 2 / 2)
    (principal_supercanonical_intermediate_excess_normalization p b hp hb)
    (div_pos (pow_pos (by linarith : 0 < 1 - b) 2) (by norm_num))
    (principal_supercanonical_envelope_normalized p b hp (by linarith) hb1)

/-- Uniform divergence over the entire upper half-line. -/
theorem principal_uniform_supercanonical_moment_lower
    (p b : ℝ) (hp : 1 < p)
    (hb : principalCanonicalEquilibriumExponent p < b) (hb1 : b < 1) (M : ℝ) :
    ∀ᶠ C : ℕ in atTop, ∀ x : ℝ, b ≤ x →
      M ≤ polynomialBenchmarkNRRGSecondMoment p (fun _ => x) C := by
  have hd := principal_supercanonical_envelope_divergence p b hp hb hb1
  filter_upwards [(tendsto_atTop.1 hd) M, eventually_ge_atTop (4 : ℕ)] with C hM hC
  intro x hx
  exact hM.trans ((principal_supercanonical_envelope_le_diagonal p b hp
    (fun _ => x) C hC hx).trans
      (polynomialPrincipal_components_le_moment p hp (fun _ => x) C hC).1)

/-- Moving trajectories eventually above the reference diverge. -/
theorem principal_uniform_supercanonical_moving_divergence
    (p b : ℝ) (hp : 1 < p)
    (hb : principalCanonicalEquilibriumExponent p < b) (hb1 : b < 1)
    (s : ℕ → ℝ) (hs : ∀ᶠ C : ℕ in atTop, b ≤ s C) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p s) atTop atTop := by
  apply principal_divergence_of_eventually_le (principalSupercanonicalEnvelope p b) _
    (principal_supercanonical_envelope_divergence p b hp hb hb1)
  filter_upwards [hs, eventually_ge_atTop (4 : ℕ)] with C hsb hC
  exact (principal_supercanonical_envelope_le_diagonal p b hp s C hC hsb).trans
    (polynomialPrincipal_components_le_moment p hp s C hC).1

/-- Bounded moments exclude the upper half-line eventually. -/
theorem principal_bounded_moment_eventually_below_supercanonical
    (p b : ℝ) (hp : 1 < p)
    (hb : principalCanonicalEquilibriumExponent p < b) (hb1 : b < 1)
    (s : ℕ → ℝ) (M : ℝ) (hM : ∀ᶠ C : ℕ in atTop,
      polynomialBenchmarkNRRGSecondMoment p s C ≤ M) :
    ∀ᶠ C : ℕ in atTop, s C < b := by
  have hd := principal_supercanonical_envelope_divergence p b hp hb hb1
  filter_upwards [(tendsto_atTop.1 hd) (M + 1), hM,
    eventually_ge_atTop (4 : ℕ)] with C hD hB hC
  by_contra hn
  have h := (principal_supercanonical_envelope_le_diagonal p b hp s C hC
    (le_of_not_gt hn)).trans
      (polynomialPrincipal_components_le_moment p hp s C hC).1
  linarith

end
end NRRGProportionalCutoff
