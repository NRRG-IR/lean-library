import NRRG.Cutoff.PolynomialSuperlinear.AP.Support.Weights

/-!
# Factoring the inclusion probability by AP support cardinality

For fixed support size d, the inclusion probability depends only on
(K,m,d), not on the particular ordered rank pairs.  We factor it out
of the deterministic rank-weight sum.  No asymptotic assertion is made.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The deterministic rank-weight mass of support class `d`. -/
def apSupportClassWeight (C K d : ℕ) : ℝ :=
  ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
    if (apPairSupport p q).card = d then
      rankErrorWeight C (fun _ => 0) p *
        rankErrorWeight C (fun _ => 0) q
    else 0

/-- Exact separation of sampling and rank geometry within a support class. -/
theorem apSupportClassMoment_factor (C K m d : ℕ) :
    apSupportClassMoment C K m d =
      ((m.choose d : ℝ) / (K.choose d : ℝ)) *
        apSupportClassWeight C K d := by
  classical
  unfold apSupportClassMoment apSupportClassWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : (apPairSupport p q).card = d
  · simp only [ite_eq_left h]
    rw [h]
  · simp only [ite_eq_right h, mul_zero]

/-- The four-class conditional moment, with each probability factored out. -/
theorem apSupportClassMoment_sum_factor (C K m : ℕ) :
    (∑ d ∈ Finset.Icc 1 4, apSupportClassMoment C K m d) =
      ∑ d ∈ Finset.Icc 1 4,
        ((m.choose d : ℝ) / (K.choose d : ℝ)) *
          apSupportClassWeight C K d := by
  apply Finset.sum_congr rfl
  intro d _
  exact apSupportClassMoment_factor C K m d

/-- Exact benchmark decomposition with deterministic support weights. -/
theorem benchmarkAPSecondMoment_support_factorization {C K : ℕ}
    (hCK : C ≤ K) :
    benchmarkAPSecondMoment C K =
      (∑ m : Fin (C + 1),
        ∑ d ∈ Finset.Icc 1 4,
          ((m.val.choose d : ℝ) / (K.choose d : ℝ)) *
            apSupportClassWeight C K d) / ((C : ℝ) + 1) := by
  rw [benchmarkAPSecondMoment_support_decomposition hCK]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  exact apSupportClassMoment_sum_factor C K m.val

end
end NRRGProportionalCutoff
