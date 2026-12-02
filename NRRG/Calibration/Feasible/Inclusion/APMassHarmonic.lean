import NRRG.Calibration.Feasible.Inclusion.APInteractionMass

/-! Collection I — Phase III.5F.2B.2A: diagonal and incident AP masses. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

theorem feasibleAPDiagonalMass_rankwise (C K : ℕ) :
    feasibleAPDiagonalMass C K = ∑ r : Fin K, feasibleAPWeight C (r,r) := by
  classical
  unfold feasibleAPDiagonalMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj)]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem feasibleAPDiagonalMass_harmonic (C K : ℕ) :
    feasibleAPDiagonalMass C K = harmonic K 1 / (C : ℝ) := by
  rw [feasibleAPDiagonalMass_rankwise]
  unfold harmonic
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  rw [feasibleAPWeight_diagonal]
  rw [Real.rpow_neg_one]
  unfold rank
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]

theorem feasibleAPIncidentMass_rankwise {K : ℕ} (C : ℕ) (r : Fin K) :
    feasibleAPIncidentMass C r =
      (∑ j : Fin K, if j ≠ r then feasibleAPWeight C (r,j) else 0) +
      (∑ i : Fin K, if i ≠ r then feasibleAPWeight C (i,r) else 0) := by
  classical
  unfold feasibleAPIncidentMass
  have hp (p : Fin K × Fin K) :
      (if p.1 ≠ p.2 ∧ (p.1 = r ∨ p.2 = r) then feasibleAPWeight C p else 0) =
      (if p.1 = r ∧ p.2 ≠ r then feasibleAPWeight C p else 0) +
      (if p.2 = r ∧ p.1 ≠ r then feasibleAPWeight C p else 0) := by
    rcases p with ⟨i,j⟩
    by_cases hi : i = r
    · subst i
      by_cases hj : j = r
      · subst j
        simp
      · simp [hj, Ne.symm hj]
    · by_cases hj : j = r
      · subst j
        simp [hi]
      · simp [hi, hj]
  simp_rw [hp]
  rw [Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hi
      simp [hi]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact (h (Finset.mem_univ _)).elim

theorem feasibleAPIncidentMass_ordered {K : ℕ} (C : ℕ) (r : Fin K) :
    feasibleAPIncidentMass C r =
      (∑ j : Fin K, if j < r then 1 / ((C : ℝ) * rank r) else 0) +
      (∑ i : Fin K, if r < i then 1 / ((C : ℝ) * rank i) else 0) := by
  rw [feasibleAPIncidentMass_rankwise]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : j < r
    · simp [feasibleAPWeight, rank, h, ne_of_lt h, le_of_lt h]
    · by_cases he : j = r
      · subst j
        simp
      · have hn : ¬ j ≤ r := fun hl => h (lt_of_le_of_ne hl he)
        simp [feasibleAPWeight, h, he, hn]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : r < i
    · simp [feasibleAPWeight, rank, h, Ne.symm (ne_of_lt h), le_of_lt h]
    · by_cases he : i = r
      · subst i
        simp
      · have hn : ¬ r ≤ i := fun hl => h (lt_of_le_of_ne hl (Ne.symm he))
        simp [feasibleAPWeight, h, he, hn]

end
end NRRGProportionalCutoff
