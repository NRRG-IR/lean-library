import NRRG.Calibration.Feasible.Harmonic.Risk

/-! Collection I — Phase III.5F.3A: finite Euler sum identities. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

theorem feasibleEuler_harmonic_succ (K : ℕ) (s : ℝ) :
    harmonic (K + 1) s = harmonic K s + ((K : ℝ) + 1) ^ (-s) := by
  rw [harmonic_eq_powerSum, harmonic_eq_powerSum]
  unfold powerSum
  rw [Finset.sum_range_succ]

theorem feasibleEulerSum_range (K : ℕ) (s : ℝ) :
    feasibleEulerSum K s =
      ∑ i ∈ Finset.range K, harmonic (i + 1) 1 * ((i : ℝ) + 1) ^ (-s) := by
  unfold feasibleEulerSum rank
  exact Fin.sum_univ_eq_sum_range
    (fun i : ℕ => harmonic (i + 1) 1 * ((i : ℝ) + 1) ^ (-s)) K

theorem feasibleEulerSum_succ (K : ℕ) (s : ℝ) :
    feasibleEulerSum (K + 1) s = feasibleEulerSum K s +
      harmonic (K + 1) 1 * ((K : ℝ) + 1) ^ (-s) := by
  rw [feasibleEulerSum_range, feasibleEulerSum_range, Finset.sum_range_succ]

theorem feasibleEulerSum_zero_degree (K : ℕ) :
    feasibleEulerSum K 0 = ((K : ℝ) + 1) * harmonic K 1 - (K : ℝ) := by
  induction K with
  | zero => simp [feasibleEulerSum, harmonic]
  | succ K ih =>
    rw [feasibleEulerSum_succ, ih, feasibleEuler_harmonic_succ K 1]
    push_cast
    simp only [neg_zero, Real.rpow_zero, mul_one, Real.rpow_neg_one]
    have hn : (K : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]; ring

theorem feasibleEulerSum_one_degree (K : ℕ) :
    feasibleEulerSum K 1 = (harmonic K 1 ^ 2 + harmonic K 2) / 2 := by
  induction K with
  | zero => simp [feasibleEulerSum, harmonic]
  | succ K ih =>
    rw [feasibleEulerSum_succ, ih, feasibleEuler_harmonic_succ K 1,
      feasibleEuler_harmonic_succ K 2]
    have h : ((K : ℝ) + 1) ^ (-(2 : ℝ)) =
        (((K : ℝ) + 1) ^ (-(1 : ℝ))) ^ 2 := by
      have hp : 0 < (K : ℝ) + 1 := by positivity
      rw [pow_two, ← Real.rpow_add hp]
      norm_num
    rw [h]
    ring

end
end NRRGProportionalCutoff
