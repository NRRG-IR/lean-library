import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.Scaling

/-!
# Discrete integral-comparison reduction

This module isolates the finite telescoping argument required for sharp
harmonic integral bounds. The derivative/power estimates are deliberately
explicit hypotheses, not axioms; they are the next analytic proof obligation.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- A lower integral comparison follows from the appropriate one-step
    inequality for the proposed antiderivative. -/
theorem principal_harmonic_lower_of_antiderivative_steps
    (s : ℝ) (F : ℕ → ℝ)
    (hstep : ∀ n : ℕ, F (n + 2) - F (n + 1) ≤
      ((n + 1 : ℕ) : ℝ) ^ (-s)) :
    ∀ K : ℕ, F (K + 1) - F 1 ≤ harmonic K s := by
  intro K
  induction K with
  | zero =>
      simp [harmonic]
  | succ K ih =>
      have hs := principal_harmonic_succ K s
      have hb := hstep K
      rw [hs]
      have hid : K + 1 + 1 = K + 2 := by omega
      rw [hid]
      linarith

/-- The upper integral comparison follows from its complementary one-step
    inequality; the initial rank of weight one is treated exactly. -/
theorem principal_harmonic_upper_of_antiderivative_steps
    (s : ℝ) (F : ℕ → ℝ)
    (hstep : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-s) ≤
      F (n + 2) - F (n + 1)) :
    ∀ K : ℕ, 1 ≤ K → harmonic K s ≤ 1 + F K - F 1 := by
  intro K
  induction K with
  | zero =>
      intro hK
      omega
  | succ K ih =>
      intro _
      cases K with
      | zero =>
          rw [principal_harmonic_succ]
          simp [harmonic, rank]
      | succ n =>
          have hprev : 1 ≤ n + 1 := by omega
          have hb := ih hprev
          have hs := principal_harmonic_succ (n + 1) s
          have hinc := hstep n
          rw [hs]
          have hweight :
              (((n + 1 + 1 : ℕ) : ℝ) ^ (-s)) =
                (((n + 2 : ℕ) : ℝ) ^ (-s)) := by
            have hindex : n + 1 + 1 = n + 2 := by omega
            rw [hindex]
          rw [hweight]
          linarith

/-- The two-sided integral comparison is a purely discrete consequence
    of the two adjacent-interval estimates. -/
theorem principal_harmonic_integral_comparison_of_steps
    (s : ℝ) (F : ℕ → ℝ)
    (hlower : ∀ n : ℕ, F (n + 2) - F (n + 1) ≤
      ((n + 1 : ℕ) : ℝ) ^ (-s))
    (hupper : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-s) ≤
      F (n + 2) - F (n + 1))
    (K : ℕ) (hK : 1 ≤ K) :
    F (K + 1) - F 1 ≤ harmonic K s ∧
      harmonic K s ≤ 1 + F K - F 1 := by
  exact ⟨principal_harmonic_lower_of_antiderivative_steps s F hlower K,
    principal_harmonic_upper_of_antiderivative_steps s F hupper K hK⟩

end
end NRRGProportionalCutoff
