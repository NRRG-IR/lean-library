import NRRG.Cutoff.PolynomialSuperlinear.AP.Support.SingletonInnerSum

/-!
# Outer-sum reduction for the singleton AP support class

The already established inner-sum characterization reduces the complete
singleton class to a single sum over diagonal ordered pairs.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Exact reduction of the one-rank support-class mass to diagonal terms. -/
theorem apSupportClassWeight_one_diagonal (C K : ℕ) :
    apSupportClassWeight C K 1 =
      ∑ r : Fin K,
        rankErrorWeight C (fun _ => (0 : ℝ)) (r, r) *
          rankErrorWeight C (fun _ => (0 : ℝ)) (r, r) := by
  classical
  unfold apSupportClassWeight
  rw [Fintype.sum_prod_type]
  have hinner (a b : Fin K) :
      (∑ q : Fin K × Fin K,
        if (apPairSupport (a, b) q).card = 1 then
          rankErrorWeight C (fun _ => (0 : ℝ)) (a, b) *
            rankErrorWeight C (fun _ => (0 : ℝ)) q
        else 0) =
      if a = b then
        rankErrorWeight C (fun _ => (0 : ℝ)) (a, a) *
          rankErrorWeight C (fun _ => (0 : ℝ)) (a, a)
      else 0 := by
    by_cases h : a = b
    · subst b
      simpa using apSingleton_inner_diagonal (C := C) a
    · simp [h, apSingleton_inner_off_diagonal (C := C) (a, b) h]
  simp_rw [hinner]
  simp

/-- An exact reciprocal-square formula, without assuming `C > 0`. -/
theorem apSupportClassWeight_one_reciprocal_square (C K : ℕ) :
    apSupportClassWeight C K 1 =
      ∑ r : Fin K, (1 / ((C : ℝ) * rank r)) ^ 2 := by
  rw [apSupportClassWeight_one_diagonal]
  apply Finset.sum_congr rfl
  intro r _
  exact rankErrorWeight_zero_diag_square r

end
end NRRGProportionalCutoff
