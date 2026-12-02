import NRRG.Cutoff.PolynomialSuperlinear.AP.FourRank.Reduction

/-!
# Exact four-support sampling coefficient

An unconditional closed formula at cutoffs `K ≥ 4`. This is the arithmetic
foundation for the forthcoming polynomial cutoff bound.
-/

namespace NRRGProportionalCutoff
noncomputable section

private theorem choose_two_real_four (n : ℕ) :
    (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    simp only [Nat.choose_one_right] at h
    have h' : ((n + 1 : ℕ) : ℝ) * (n : ℝ) =
        ((n + 1).choose 2 : ℝ) * 2 := by exact_mod_cast h
    push_cast at h' ⊢
    nlinarith

private theorem choose_three_real_four (n : ℕ) :
    (n.choose 3 : ℝ) * 6 =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 2
    have h' : (((n + 1).choose 3 : ℝ) * 3) =
        ((n + 1 : ℕ) : ℝ) * (n.choose 2 : ℝ) := by
      exact_mod_cast h.symm
    have ht := choose_two_real_four n
    push_cast at h' ⊢
    linear_combination 2 * h' + ((n : ℝ) + 1) * ht

private theorem choose_four_real_four (n : ℕ) :
    (n.choose 4 : ℝ) * 24 =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 3
    have h' : (((n + 1).choose 4 : ℝ) * 4) =
        ((n + 1 : ℕ) : ℝ) * (n.choose 3 : ℝ) := by
      exact_mod_cast h.symm
    have ht := choose_three_real_four n
    push_cast at h' ⊢
    linear_combination 6 * h' + ((n : ℝ) + 1) * ht

private theorem choose_five_shift_four (C : ℕ) :
    ((C + 1).choose 5 : ℝ) * 120 =
      ((C : ℝ) + 1) * (C : ℝ) * ((C : ℝ) - 1) *
        ((C : ℝ) - 2) * ((C : ℝ) - 3) := by
  have h := Nat.add_one_mul_choose_eq C 4
  have h' : (((C + 1).choose 5 : ℝ) * 5) =
      ((C + 1 : ℕ) : ℝ) * (C.choose 4 : ℝ) := by
    exact_mod_cast h.symm
  have ht := choose_four_real_four C
  push_cast at h'
  linear_combination 24 * h' + ((C : ℝ) + 1) * ht

/-- Exact four-support sampling coefficient for `K ≥ 4`. -/
theorem apFourRankSamplingCoefficient_closed (C K : ℕ) (hK : 4 ≤ K) :
    apFourRankSamplingCoefficient C K =
      ((C : ℝ) * ((C : ℝ) - 1) * ((C : ℝ) - 2) * ((C : ℝ) - 3)) /
        (5 * ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 2) * ((K : ℝ) - 3))) := by
  have hkreal : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hk0 : (0 : ℝ) < K := by linarith
  have hk1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hk2 : (0 : ℝ) < (K : ℝ) - 2 := by linarith
  have hk3 : (0 : ℝ) < (K : ℝ) - 3 := by linarith
  have hc1 : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have hc := choose_five_shift_four C
  have hk := choose_four_real_four K
  have hkpos : (K.choose 4 : ℝ) ≠ 0 := by
    have hprod : 0 < (K : ℝ) * ((K : ℝ) - 1) *
        ((K : ℝ) - 2) * ((K : ℝ) - 3) := by positivity
    intro hz
    rw [hz] at hk
    nlinarith
  have hden : ((C : ℝ) + 1) * (K.choose 4 : ℝ) ≠ 0 :=
    mul_ne_zero (ne_of_gt hc1) hkpos
  have hpoly : 5 * ((K : ℝ) * ((K : ℝ) - 1) *
      ((K : ℝ) - 2) * ((K : ℝ) - 3)) ≠ 0 := by positivity
  have hc' : ((C + 1).choose 5 : ℝ) =
      (((C : ℝ) + 1) * (C : ℝ) * ((C : ℝ) - 1) *
        ((C : ℝ) - 2) * ((C : ℝ) - 3)) / 120 := by
    apply (eq_div_iff (by norm_num : (120 : ℝ) ≠ 0)).2
    nlinarith [hc]
  have hk' : (K.choose 4 : ℝ) =
      ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 2) *
        ((K : ℝ) - 3)) / 24 := by
    apply (eq_div_iff (by norm_num : (24 : ℝ) ≠ 0)).2
    nlinarith [hk]
  unfold apFourRankSamplingCoefficient
  rw [hc', hk']
  field_simp; ring

end
end NRRGProportionalCutoff
