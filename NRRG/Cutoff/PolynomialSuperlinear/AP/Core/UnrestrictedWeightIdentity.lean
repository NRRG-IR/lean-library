import NRRG.Cutoff.PolynomialSuperlinear.AP.HigherSupport.MomentEnvelope

/-!
# Exact unrestricted AP rank-pair weight identity

For every fixed upper rank a, there are a.val + 1 lower ranks b ≤ a.
Each contributes the same reciprocal weight. The inner sum is therefore
-1/C, independently of a, when C > 0.
-/

namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

private theorem rankErrorWeight_zero_formula (C K : ℕ) (a b : Fin K) :
    rankErrorWeight C (fun _ => (0 : ℝ)) (a,b) =
      if b ≤ a then -(1 / ((C : ℝ) * ((a.val : ℝ) + 1))) else 0 := by
  simp [rankErrorWeight]
  split_ifs <;> ring

/-- The unrestricted sum of the zero-score AP rank-pair weights is -K/C.
    This is a finite identity, not an asymptotic estimate. -/
theorem apUnrestrictedWeightSum_exact (C K : ℕ) (hC : 0 < C) :
    (∑ p : Fin K × Fin K,
      rankErrorWeight C (fun _ => (0 : ℝ)) p) =
      -((K : ℝ) / (C : ℝ)) := by
  classical
  rw [Fintype.sum_prod_type]
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  have hrow : ∀ a : Fin K,
      (∑ b : Fin K, rankErrorWeight C (fun _ => (0 : ℝ)) (a,b)) =
        -(1 / (C : ℝ)) := by
    intro a
    simp_rw [rankErrorWeight_zero_formula]
    rw [← Finset.sum_filter]
    have hcard : (Finset.univ.filter (fun b : Fin K => b ≤ a)).card = a.val + 1 := by
      have heq : (Finset.univ.filter (fun b : Fin K => b ≤ a)) =
          Finset.Iic a := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      rw [heq]
      exact Fin.card_Iic a
    simp only [Finset.sum_const, nsmul_eq_mul, hcard]
    have ha : (0 : ℝ) < (a.val : ℝ) + 1 := by positivity
    field_simp
    push_cast
    ring_nf
  simp_rw [hrow]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp

end
end NRRGProportionalCutoff
