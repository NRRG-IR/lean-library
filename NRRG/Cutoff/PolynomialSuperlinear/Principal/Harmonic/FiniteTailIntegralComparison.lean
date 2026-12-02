import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.SupercriticalConvergence

/-! # Finite Tail Integral Comparison -/

namespace NRRGProportionalCutoff
noncomputable section

/-- Telescoping comparison between arbitrary positive cutoffs. -/
theorem principal_harmonic_finite_tail_antiderivative_bounds
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≠ 1)
    (K N : ℕ) (hK : 1 ≤ K) (hKN : K ≤ N) :
    principal_power_antiderivative s (N + 1) -
      principal_power_antiderivative s (K + 1) ≤ harmonic N s - harmonic K s ∧
    harmonic N s - harmonic K s ≤
      principal_power_antiderivative s N - principal_power_antiderivative s K := by
  induction N with
  | zero => omega
  | succ n ih =>
      by_cases he : K = n + 1
      · subst K
        simp
      · have hkn : K ≤ n := by omega
        have hn : 1 ≤ n := by omega
        obtain ⟨hl, hu⟩ := ih hkn
        have hlow := (principal_power_antiderivative_step_bounds s hs hs1 n).2
        have hup := (principal_power_antiderivative_step_bounds s hs hs1 (n - 1)).1
        have hidx1 : n - 1 + 1 = n := by omega
        have hidx2 : n - 1 + 2 = n + 1 := by omega
        rw [hidx2, hidx1] at hup
        rw [principal_harmonic_succ]
        have hidx3 : n + 1 + 1 = n + 2 := by omega
        rw [hidx3]
        constructor <;> linarith

/-- Explicit supercritical finite-tail integral sandwich. -/
theorem principal_harmonic_supercritical_finite_tail_bounds
    (s : ℝ) (hs : 1 < s) (K N : ℕ)
    (hK : 1 ≤ K) (hKN : K ≤ N) :
    (((K + 1 : ℕ) : ℝ) ^ (1 - s) - ((N + 1 : ℕ) : ℝ) ^ (1 - s)) /
      (s - 1) ≤ harmonic N s - harmonic K s ∧
    harmonic N s - harmonic K s ≤
      ((K : ℝ) ^ (1 - s) - (N : ℝ) ^ (1 - s)) / (s - 1) := by
  have hne : 1 - s ≠ 0 := by linarith
  have hd : s - 1 ≠ 0 := by linarith
  have h := principal_harmonic_finite_tail_antiderivative_bounds
    s (by linarith) (by linarith) K N hK hKN
  have heq (a b : ℕ) : principal_power_antiderivative s b -
      principal_power_antiderivative s a =
      ((a : ℝ) ^ (1 - s) - (b : ℝ) ^ (1 - s)) / (s - 1) := by
    unfold principal_power_antiderivative
    field_simp [hne, hd]; ring
  rw [heq (K + 1) (N + 1), heq K N] at h
  exact h

end
end NRRGProportionalCutoff
