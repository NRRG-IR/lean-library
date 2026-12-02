import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.ExponentComparison

/-! Uniform divergence below the canonical exponent, including negative exponents. -/
open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- At a feasible capacity the off-diagonal component decreases with the exponent. -/
theorem principal_offDiagonal_antitone_exponent
    (p : ℝ) (hp : 1 < p) (s t : ℕ → ℝ) (C : ℕ)
    (hC : 4 ≤ C) (hst : s C ≤ t C) :
    polynomialPrincipalOffDiagonal p t C ≤
      polynomialPrincipalOffDiagonal p s C := by
  let K : ℕ := Nat.ceil ((C : ℝ) ^ p)
  have hCK : C ≤ K := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
  have hK : 2 ≤ K := by omega
  have hC1 : 1 ≤ C := by omega
  have h := principal_harmonic_amplification_antitone_exponent C K
    (s C) (t C) hC1 hCK hst
  have hnon : 0 ≤ harmonic K (t C) / harmonic C (t C) :=
    div_nonneg (principal_harmonic_nonneg K (t C))
      (principal_harmonic_nonneg C (t C))
  have hsq : (harmonic K (t C) / harmonic C (t C)) ^ 2 ≤
      (harmonic K (s C) / harmonic C (s C)) ^ 2 := by
    simpa only [pow_two] using mul_le_mul h h hnon (hnon.trans h)
  let q : ℝ := ((C : ℝ) * ((C : ℝ) - 1)) /
    (3 * (K : ℝ) * ((K : ℝ) - 1))
  have hq : 0 ≤ q := principal_offDiagonal_coefficient_nonneg C K hK
  have hpow : 0 ≤ (C : ℝ) ^ (p - 1 / p) := Real.rpow_nonneg (by positivity) _
  change (C : ℝ) ^ (p - 1 / p) * (q * harmonic K (t C) ^ 2) /
      harmonic C (t C) ^ 2 ≤
    (C : ℝ) ^ (p - 1 / p) * (q * harmonic K (s C) ^ 2) /
      harmonic C (s C) ^ 2
  have he (x y : ℝ) : (C : ℝ) ^ (p - 1 / p) * (q * x ^ 2) / y ^ 2 =
      ((C : ℝ) ^ (p - 1 / p) * q) * (x / y) ^ 2 := by
    rw [div_pow]
    ring
  rw [he, he]
  exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hpow hq)

/-- Uniform divergence: the capacity threshold works for every exponent below a. -/
theorem principal_uniform_subcanonical_moment_lower
    (p a : ℝ) (hp : 1 < p) (ha0 : 0 ≤ a)
    (ha : a < principalCanonicalEquilibriumExponent p) (M : ℝ) :
    ∀ᶠ C : ℕ in atTop, ∀ x : ℝ, x ≤ a →
      M ≤ polynomialBenchmarkNRRGSecondMoment p (fun _ => x) C := by
  have hd := principal_subcanonical_offDiagonal_divergence p a hp ha0 ha
  filter_upwards [(tendsto_atTop.1 hd) M, eventually_ge_atTop (4 : ℕ)] with C hM hC
  intro x hx
  exact hM.trans ((principal_offDiagonal_antitone_exponent p hp
    (fun _ => x) (fun _ => a) C hC hx).trans
      (polynomialPrincipal_components_le_moment p hp (fun _ => x) C hC).2)

/-- Any eventually subcanonical moving trajectory has divergent moment. -/
theorem principal_uniform_subcanonical_moving_divergence
    (p a : ℝ) (hp : 1 < p) (ha0 : 0 ≤ a)
    (ha : a < principalCanonicalEquilibriumExponent p) (s : ℕ → ℝ)
    (hs : ∀ᶠ C : ℕ in atTop, s C ≤ a) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p s) atTop atTop := by
  apply principal_divergence_of_eventually_le
    (polynomialPrincipalOffDiagonal p (fun _ => a)) _
    (principal_subcanonical_offDiagonal_divergence p a hp ha0 ha)
  filter_upwards [hs, eventually_ge_atTop (4 : ℕ)] with C hsa hC
  exact (principal_offDiagonal_antitone_exponent p hp s (fun _ => a) C hC hsa).trans
    (polynomialPrincipal_components_le_moment p hp s C hC).2

/-- Bounded moments exclude the entire subcanonical region eventually. -/
theorem principal_bounded_moment_eventually_above_subcanonical
    (p a : ℝ) (hp : 1 < p) (ha0 : 0 ≤ a)
    (ha : a < principalCanonicalEquilibriumExponent p) (s : ℕ → ℝ)
    (M : ℝ) (hM : ∀ᶠ C : ℕ in atTop,
      polynomialBenchmarkNRRGSecondMoment p s C ≤ M) :
    ∀ᶠ C : ℕ in atTop, a < s C := by
  have hd := principal_subcanonical_offDiagonal_divergence p a hp ha0 ha
  filter_upwards [(tendsto_atTop.1 hd) (M + 1), hM,
    eventually_ge_atTop (4 : ℕ)] with C hD hB hC
  by_contra hn
  have h := (principal_offDiagonal_antitone_exponent p hp s (fun _ => a)
    C hC (le_of_not_gt hn)).trans
      (polynomialPrincipal_components_le_moment p hp s C hC).2
  linarith

end
end NRRGProportionalCutoff
