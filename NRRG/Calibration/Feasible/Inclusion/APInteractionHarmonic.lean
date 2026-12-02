import NRRG.Calibration.Feasible.Inclusion.APMassHarmonic

/-! Collection I — Phase III.5F.2B.2B: exact harmonic AP interaction. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

theorem feasibleAPTotalMass_harmonic (C K : ℕ) :
    feasibleAPTotalMass C K = (K : ℝ) / C := by
  classical
  unfold feasibleAPTotalMass
  rw [Fintype.sum_prod_type]
  have h (i : Fin K) : (∑ j : Fin K, feasibleAPWeight C (i,j)) = 1 / (C : ℝ) := by
    calc
      _ = ∑ j : Fin K, prefixWeight i j * (1 / ((C : ℝ) * rank i)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ≤ i <;> simp [feasibleAPWeight, prefixWeight, rank, hj]
      _ = rank i * (1 / ((C : ℝ) * rank i)) := by
        rw [← Finset.sum_mul, prefixWeight_total]
      _ = _ := by
        have hi : rank i ≠ 0 := by unfold rank; positivity
        by_cases hc : (C : ℝ) = 0
        · simp [hc]
        · field_simp
  simp_rw [h]
  simp [div_eq_mul_inv]

theorem feasibleAPIncidentHead_harmonic {K : ℕ} (C : ℕ) (r : Fin K) :
    (∑ j : Fin K, if j < r then 1 / ((C : ℝ) * rank r) else 0) =
      (1 - 1 / rank r) / (C : ℝ) := by
  classical
  have h (j : Fin K) :
      (if j < r then 1 / ((C : ℝ) * rank r) else 0) =
      (prefixWeight r j - if j = r then 1 else 0) * (1 / ((C : ℝ) * rank r)) := by
    rcases lt_trichotomy j r with hj | hj | hj
    · simp [prefixWeight, hj, le_of_lt hj, ne_of_lt hj]
    · subst j; simp [prefixWeight]
    · simp [prefixWeight, not_lt_of_ge (le_of_lt hj), not_le_of_gt hj, Ne.symm (ne_of_lt hj)]
  simp_rw [h]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, prefixWeight_total]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hr : rank r ≠ 0 := by unfold rank; positivity
  by_cases hc : (C : ℝ) = 0
  · simp [hc]
  · field_simp

theorem feasibleAPHarmonicPrefix {K : ℕ} (r : Fin K) :
    (∑ i : Fin K, if i ≤ r then 1 / rank i else 0) = harmonic (r.val + 1) 1 := by
  classical
  rw [harmonic_eq_powerSum]
  unfold powerSum
  change (∑ i : Fin K, if i.val ≤ r.val then 1 / ((i.val : ℝ) + 1) else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i ≤ r.val then 1 / ((i : ℝ) + 1) else 0)]
  rw [← Finset.sum_filter]
  have he : (Finset.range K).filter (fun i => i ≤ r.val) = Finset.range (r.val + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have hr := r.isLt
    omega
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  simp [Real.rpow_neg_one, one_div]

theorem feasibleAPIncidentTail_harmonic {K : ℕ} (C : ℕ) (r : Fin K) :
    (∑ i : Fin K, if r < i then 1 / ((C : ℝ) * rank i) else 0) =
      (harmonic K 1 - harmonic (r.val + 1) 1) / (C : ℝ) := by
  have h (i : Fin K) :
      (if r < i then 1 / ((C : ℝ) * rank i) else 0) =
      (1 / rank i - if i ≤ r then 1 / rank i else 0) / (C : ℝ) := by
    by_cases hi : i ≤ r
    · simp [hi, not_lt_of_ge hi]
    · simp [hi, lt_of_not_ge hi, div_eq_mul_inv, mul_inv_rev]
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, feasibleAPHarmonicPrefix]
  have htotal : (∑ i : Fin K, 1 / rank i) = harmonic K 1 := by
    unfold harmonic
    apply Finset.sum_congr rfl
    intro i _
    simp [Real.rpow_neg_one, one_div]
  rw [htotal]

theorem feasibleAPIncidentMass_harmonic {K : ℕ} (C : ℕ) (r : Fin K) :
    feasibleAPIncidentMass C r =
      (1 - 1 / rank r + harmonic K 1 - harmonic (r.val + 1) 1) / (C : ℝ) := by
  rw [feasibleAPIncidentMass_ordered, feasibleAPIncidentHead_harmonic,
    feasibleAPIncidentTail_harmonic]
  ring

theorem feasibleAPInteraction_harmonic {K : ℕ} (C : ℕ) (r : Fin K) :
    feasibleAPInteraction C r =
      (feasibleInclusion C K 3 * (K : ℝ) +
        (feasibleInclusion C K 2 - feasibleInclusion C K 3) *
          (1 + 2 * harmonic K 1 - harmonic (r.val + 1) 1) +
        (feasibleInclusion C K 1 - 2 * feasibleInclusion C K 2 +
          feasibleInclusion C K 3) / rank r) / (C : ℝ) := by
  rw [feasibleAPInteraction_mass, feasibleAPTotalMass_harmonic,
    feasibleAPDiagonalMass_harmonic, feasibleAPIncidentMass_harmonic,
    feasibleAPWeight_diagonal]
  unfold rank
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end
end NRRGProportionalCutoff
