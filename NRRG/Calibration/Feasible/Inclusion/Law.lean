import NRRG.Calibration.Feasible.Refined.Risk

/-! Collection I — Phase III.5F.3B.3A: binomial inclusion foundations. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

theorem feasibleChoose_hockeyStick (L j : ℕ) :
    (∑ m ∈ Finset.range (L + 1), Nat.choose m j) = Nat.choose (L + 1) (j + 1) := by
  induction L with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      change Nat.choose 0 (j + 1) = Nat.choose 1 (j + 1 + 1)
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : 1 < j + 1 + 1)]
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    change Nat.choose (L + 1) (j + 1) + Nat.choose (L + 1) j =
      Nat.choose ((L + 1) + 1) (j + 1)
    rw [Nat.add_comm (Nat.choose (L + 1) (j + 1)) (Nat.choose (L + 1) j)]
    exact (Nat.choose_succ_succ (L + 1) j).symm

theorem feasibleChoose_adjacent (L j : ℕ) :
    (j + 1) * Nat.choose (L + 1) (j + 1) =
      (L + 1) * Nat.choose L j := by
  induction L generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < j + 1 + 1),
        Nat.choose_eq_zero_of_lt (by omega : 0 < j + 1)]
      simp
  | succ L ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ (L + 1) (j + 1)]
      have ha := ih (j + 1)
      have hb := ih j
      have hp := Nat.choose_succ_succ L j
      nlinarith only [ha, hb, hp]

theorem feasibleBinomialInclusion_closed (L K j : ℕ) (hj : j ≤ K) :
    (∑ m ∈ Finset.range (L + 1), (Nat.choose m j : ℝ) / Nat.choose K j) /
        ((L : ℝ) + 1) =
      (Nat.choose L j : ℝ) / (((j : ℝ) + 1) * Nat.choose K j) := by
  have hk : (Nat.choose K j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hj))
  have hL : (L : ℝ) + 1 ≠ 0 := by positivity
  have hj' : (j : ℝ) + 1 ≠ 0 := by positivity
  have hs : (∑ m ∈ Finset.range (L + 1), (Nat.choose m j : ℝ)) =
      (Nat.choose (L + 1) (j + 1) : ℝ) := by
    exact_mod_cast (feasibleChoose_hockeyStick L j)
  have ha : ((j : ℝ) + 1) * (Nat.choose (L + 1) (j + 1) : ℝ) =
      ((L : ℝ) + 1) * (Nat.choose L j : ℝ) := by
    exact_mod_cast (feasibleChoose_adjacent L j)
  rw [← Finset.sum_div, hs]
  field_simp [hk, hL, hj']
  nlinarith only [ha]

theorem feasibleBinomialInclusion_subcapacity (K j : ℕ) (hj : j ≤ K) :
    (∑ m ∈ Finset.range (K + 1), (Nat.choose m j : ℝ) / Nat.choose K j) /
        ((K : ℝ) + 1) = 1 / ((j : ℝ) + 1) := by
  rw [feasibleBinomialInclusion_closed K K j hj]
  have hk : (Nat.choose K j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hj))
  have hj' : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk, hj']

end
end NRRGProportionalCutoff
