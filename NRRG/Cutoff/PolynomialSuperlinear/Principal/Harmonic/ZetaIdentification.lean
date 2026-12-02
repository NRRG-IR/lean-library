import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.SupercriticalTailAsymptotics

/-! # Zeta Identification -/

open Filter
open scoped Topology BigOperators

namespace NRRGProportionalCutoff
noncomputable section

/-- The finite harmonic head is the existing real Dirichlet partial sum. -/
theorem principal_harmonic_eq_powerSum (K : ℕ) (s : ℝ) :
    harmonic K s = powerSum K s := by
  induction K with
  | zero => simp [harmonic, powerSum]
  | succ k ih =>
      rw [principal_harmonic_succ, ih]
      unfold powerSum
      rw [Finset.sum_range_succ]; simp only [Nat.cast_add, Nat.cast_one]

/-- The real Dirichlet series converges to the harmonic supremum. -/
theorem principal_harmonic_supercritical_hasSum (s : ℝ) (hs : 1 < s) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ (-s))
      (⨆ K : ℕ, harmonic K s) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hshift : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h
  have ht := principal_harmonic_supercritical_tendsto s hs
  have ht' : Tendsto (fun K : ℕ => powerSum K s) atTop
      (𝓝 (⨆ K : ℕ, harmonic K s)) := by
    simpa only [principal_harmonic_eq_powerSum] using ht
  have heq := tendsto_nhds_unique ht' (powerSum_tendsto_realZeta hs)
  rw [heq]
  exact hshift.hasSum

/-- Identification with the existing real zeta function. -/
theorem principal_harmonic_supercritical_sup_eq_realZeta (s : ℝ) (hs : 1 < s) :
    (⨆ K : ℕ, harmonic K s) = realZeta s := by
  exact (principal_harmonic_supercritical_hasSum s hs).tsum_eq.symm

/-- Supercritical convergence in real zeta notation. -/
theorem principal_harmonic_supercritical_tendsto_realZeta (s : ℝ) (hs : 1 < s) :
    Tendsto (fun K : ℕ => harmonic K s) atTop (𝓝 (realZeta s)) := by
  simpa only [principal_harmonic_eq_powerSum] using (powerSum_tendsto_realZeta hs)

/-- Exact tail asymptotics in real zeta notation. -/
theorem principal_harmonic_supercritical_zeta_tail_asymptotic (s : ℝ) (hs : 1 < s) :
    Tendsto (fun K : ℕ => (K : ℝ) ^ (s - 1) * (realZeta s - harmonic K s))
      atTop (𝓝 (1 / (s - 1))) := by
  simpa only [principal_harmonic_supercritical_sup_eq_realZeta s hs] using
    (principal_harmonic_supercritical_tail_asymptotic s hs)

end
end NRRGProportionalCutoff
