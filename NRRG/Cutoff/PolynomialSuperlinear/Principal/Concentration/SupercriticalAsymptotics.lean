import NRRG.Cutoff.PolynomialSuperlinear.Principal.Concentration.SecondCriticalAsymptotics

/-! # Supercritical Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- The real zeta limit is bounded below by the first rank. -/
theorem principal_concentration_realZeta_one_le (s : ℝ) (hs : 1 < s) :
    1 ≤ realZeta s := by
  have h := (principal_harmonic_supercritical_limit_bounds s hs).1
  rw [principal_harmonic_supercritical_sup_eq_realZeta s hs] at h
  exact h

/-- Exact supercritical concentration limit. -/
theorem principal_concentration_supercritical_asymptotic
    (s : ℝ) (hs : 1 < s) :
    Tendsto (fun K : ℕ => harmonic K (2 * s) / (harmonic K s) ^ 2)
      atTop (𝓝 (realZeta (2 * s) / (realZeta s) ^ 2)) := by
  have hn := principal_harmonic_supercritical_tendsto_realZeta (2 * s) (by linarith)
  have hd := principal_harmonic_supercritical_tendsto_realZeta s hs
  have hp : 0 < realZeta s := by
    linarith [principal_concentration_realZeta_one_le s hs]
  exact hn.div (hd.pow 2) (ne_of_gt (sq_pos_of_pos hp))

/-- A strictly positive dispersion gap persists beyond the second rank. -/
theorem principal_concentration_dispersion_gap (s : ℝ) (K : ℕ) (hK : 2 ≤ K) :
    2 * (2 : ℝ) ^ (-s) ≤ (harmonic K s) ^ 2 - harmonic K (2 * s) := by
  have hbase : 2 * (2 : ℝ) ^ (-s) ≤ (harmonic 2 s) ^ 2 - harmonic 2 (2 * s) := by
    have htwo (t : ℝ) : harmonic 2 t = 1 + (2 : ℝ) ^ (-t) := by
      change harmonic (1 + 1) t = _
      rw [principal_harmonic_succ 1 t]
      have hone : harmonic 1 t = 1 := by
        rw [principal_harmonic_succ 0 t]
        simp [harmonic]
      rw [hone]
      norm_num
    rw [htwo s, htwo (2 * s)]
    have hp : (2 : ℝ) ^ (-(2 * s)) = ((2 : ℝ) ^ (-s)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [hp]
    ring_nf; exact le_rfl
  induction K, hK using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
      rw [principal_harmonic_succ k s, principal_harmonic_succ k (2 * s)]
      push_cast
      have hp : ((k : ℝ) + 1) ^ (-(2 * s)) = (((k : ℝ) + 1) ^ (-s)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ) + 1)]
        congr 1; ring
      rw [hp]
      have hh := principal_harmonic_pos k s (by omega)
      have hw : 0 ≤ ((k : ℝ) + 1) ^ (-s) := Real.rpow_nonneg (by positivity) _
      nlinarith [mul_nonneg hh.le hw]

/-- The limiting concentration is strictly between zero and one. -/
theorem principal_concentration_supercritical_limit_bounds
    (s : ℝ) (hs : 1 < s) :
    0 < realZeta (2 * s) / (realZeta s) ^ 2 ∧
      realZeta (2 * s) / (realZeta s) ^ 2 < 1 := by
  have hp : 0 < realZeta s := by
    linarith [principal_concentration_realZeta_one_le s hs]
  have hn : 0 < realZeta (2 * s) := by
    linarith [principal_concentration_realZeta_one_le (2 * s) (by linarith)]
  have hd := sq_pos_of_pos hp
  constructor
  · exact div_pos hn hd
  · have ht := ((principal_harmonic_supercritical_tendsto_realZeta s hs).pow 2).sub
        (principal_harmonic_supercritical_tendsto_realZeta (2 * s) (by linarith))
    have hg : 2 * (2 : ℝ) ^ (-s) ≤ (realZeta s) ^ 2 - realZeta (2 * s) := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with K hK
      exact principal_concentration_dispersion_gap s K hK
    have hw : 0 < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) _
    apply (div_lt_iff₀ hd).2
    linarith

end
end NRRGProportionalCutoff
