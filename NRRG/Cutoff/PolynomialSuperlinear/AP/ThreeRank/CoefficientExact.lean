import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.LogCutoffCertificate

/-!
# Exact three-support sampling coefficient

The finite binomial arithmetic is isolated from the analytic envelope.
No additional axioms or sorry are used.
-/

namespace NRRGProportionalCutoff
noncomputable section

private theorem choose_two_real (n : ℕ) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    simp only [Nat.choose_one_right] at h
    have h' : ((n + 1 : ℕ) : ℝ) * (n : ℝ) =
        ((n + 1).choose 2 : ℝ) * 2 := by exact_mod_cast h
    push_cast at h' ⊢
    nlinarith

private theorem choose_three_real (n : ℕ) :
    (n.choose 3 : ℝ) * 6 =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 2
    have h' : (((n + 1).choose 3 : ℝ) * 3) =
        ((n + 1 : ℕ) : ℝ) * (n.choose 2 : ℝ) := by
      exact_mod_cast h.symm
    rw [choose_two_real] at h'
    push_cast at h' ⊢
    nlinarith

private theorem choose_four_shift (C : ℕ) :
    ((C + 1).choose 4 : ℝ) * 24 =
      ((C : ℝ) + 1) * (C : ℝ) * ((C : ℝ) - 1) * ((C : ℝ) - 2) := by
  have h := Nat.add_one_mul_choose_eq C 3
  have h' : (((C + 1).choose 4 : ℝ) * 4) =
      ((C + 1 : ℕ) : ℝ) * (C.choose 3 : ℝ) := by
    exact_mod_cast h.symm
  have hc := choose_three_real C
  push_cast at h'
  linear_combination 6 * h' + ((C : ℝ) + 1) * hc

/-- The exact three-support coefficient for a nondegenerate cutoff. -/
theorem apThreeRankSamplingCoefficient_closed (C K : ℕ)
    (hK : 3 ≤ K) :
    apThreeRankSamplingCoefficient C K =
      ((C : ℝ) * ((C : ℝ) - 1) * ((C : ℝ) - 2)) /
        (4 * ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 2))) := by
  have hKreal : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hK2 : (0 : ℝ) < (K : ℝ) - 2 := by linarith
  have hC1 : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have hc := choose_four_shift C
  have hk := choose_three_real K
  have hkpos : (K.choose 3 : ℝ) ≠ 0 := by
    have hprod : 0 < (K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 2) := by
      positivity
    intro hz
    rw [hz] at hk
    nlinarith
  have hden : ((C : ℝ) + 1) * (K.choose 3 : ℝ) ≠ 0 :=
    mul_ne_zero (ne_of_gt hC1) hkpos
  have hpoly : 4 * ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 2)) ≠ 0 := by
    positivity
  have hc' : ((C + 1).choose 4 : ℝ) =
      (((C : ℝ) + 1) * (C : ℝ) * ((C : ℝ) - 1) * ((C : ℝ) - 2)) / 24 := by
    apply (eq_div_iff (by norm_num : (24 : ℝ) ≠ 0)).2
    nlinarith [hc]
  have hk' : (K.choose 3 : ℝ) =
      ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 2)) / 6 := by
    apply (eq_div_iff (by norm_num : (6 : ℝ) ≠ 0)).2
    nlinarith [hk]
  unfold apThreeRankSamplingCoefficient
  rw [hc', hk']
  field_simp; ring

end
end NRRGProportionalCutoff
