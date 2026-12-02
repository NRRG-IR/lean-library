import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.CoefficientTransfer

/-! # An unconditional finite coefficient estimate for the two-rank AP term -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

private theorem choose_two_cast (n : ℕ) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    simp only [Nat.choose_one_right] at h
    have h' : ((n + 1 : ℕ) : ℝ) * (n : ℝ) =
        ((n + 1).choose 2 : ℝ) * 2 := by exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_one] at *
    nlinarith

private theorem choose_three_cast_shift (C : ℕ) :
    ((C + 1).choose 3 : ℝ) * 3 =
      ((C : ℝ) + 1) * ((C : ℝ) * ((C : ℝ) - 1) / 2) := by
  have h := Nat.add_one_mul_choose_eq C 2
  have h' : (((C + 1).choose 3 : ℝ) * 3) =
      ((C + 1 : ℕ) : ℝ) * (C.choose 2 : ℝ) := by
    exact_mod_cast h.symm
  rw [choose_two_cast] at h'
  push_cast at h'
  nlinarith

/-- The exact two-rank sampling coefficient, valid for `C ≥ 1`, `K ≥ 2`. -/
theorem apTwoRankMomentCoefficient_closed (C K : ℕ)
    (hC : 0 < C) (hK : 2 ≤ K) :
    (((C + 1).choose 3 : ℝ) /
      (((C : ℝ) + 1) * (K.choose 2 : ℝ))) =
        ((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * ((K : ℝ) * ((K : ℝ) - 1))) := by
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hKge : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hC1 : (C : ℝ) + 1 ≠ 0 := by positivity
  have hK1 : (K : ℝ) - 1 ≠ 0 := by
    have hKminus : (0 : ℝ) < (K : ℝ) - 1 := by linarith
    exact ne_of_gt hKminus
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have hcoeff := choose_three_cast_shift C
  rw [choose_two_cast] 
  apply (div_eq_iff (by positivity :
    ((C : ℝ) + 1) * ((K : ℝ) * ((K : ℝ) - 1) / 2) ≠ 0)).2
  field_simp
  nlinarith [hcoeff]

/-- The coefficient inequality needed by the previously proved transfer theorem. -/
theorem apTwoRankMomentCoefficient_le_cutoff (C K : ℕ)
    (hC : 0 < C) (hK : 2 ≤ K) :
    (((C + 1).choose 3 : ℝ) /
      (((C : ℝ) + 1) * (K.choose 2 : ℝ))) ≤
        (C : ℝ) ^ 2 / (K : ℝ) ^ 2 := by
  rw [apTwoRankMomentCoefficient_closed C K hC hK]
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hKge : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hKm : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hmain : ((C : ℝ) - 1) * (K : ℝ) ≤
      3 * (C : ℝ) * ((K : ℝ) - 1) := by
    have hprod : 0 ≤ ((C : ℝ) - 1) * ((K : ℝ) - 2) := by
      apply mul_nonneg
      · have : (1 : ℝ) ≤ C := by exact_mod_cast hC
        linarith
      · linarith
    nlinarith
  apply (div_le_div_iff₀ (by positivity :
    (0 : ℝ) < 3 * ((K : ℝ) * ((K : ℝ) - 1)))
    (by positivity : (0 : ℝ) < (K : ℝ) ^ 2)).2
  have hscale : 0 ≤
      (3 * (C : ℝ) * ((K : ℝ) - 1) -
        ((C : ℝ) - 1) * (K : ℝ)) * ((C : ℝ) * (K : ℝ)) := by
    apply mul_nonneg (sub_nonneg.mpr hmain)
    positivity
  nlinarith [hscale]

/-- Fully unconditional cutoff-only bound for the two-rank contribution. -/
theorem apTwoRankMomentContribution_cutoff_unconditional
    (C K : ℕ) (hC : 0 < C) (hK : 2 ≤ K) :
    apTwoRankMomentContribution C K ≤
      (7 / (K : ℝ) ^ 2) *
        (∑ a : Fin K, 1 / ((a.val : ℝ) + 1)) ^ 2 := by
  exact apTwoRankMomentContribution_cutoff_bound C K hC (by omega)
    (apTwoRankMomentCoefficient_le_cutoff C K hC hK)

end
end NRRGProportionalCutoff
