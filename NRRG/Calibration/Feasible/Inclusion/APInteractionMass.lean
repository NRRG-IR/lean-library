import NRRG.Calibration.Feasible.Inclusion.APInteraction

/-! Collection I — Phase III.5F.2B.1: exact AP interaction mass reduction. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

def feasibleAPTotalMass (C K : ℕ) : ℝ :=
  ∑ p : Fin K × Fin K, feasibleAPWeight C p

def feasibleAPDiagonalMass (C K : ℕ) : ℝ :=
  ∑ p : Fin K × Fin K, if p.1 = p.2 then feasibleAPWeight C p else 0

def feasibleAPIncidentMass {K : ℕ} (C : ℕ) (r : Fin K) : ℝ :=
  ∑ p : Fin K × Fin K,
    if p.1 ≠ p.2 ∧ (p.1 = r ∨ p.2 = r) then feasibleAPWeight C p else 0

theorem feasibleAPInteraction_mass_pointwise {K : ℕ} (C : ℕ)
    (p : Fin K × Fin K) (r : Fin K) :
    feasibleInclusion C K (({p.1,p.2} : Finset (Fin K)) ∪ {r}).card *
      feasibleAPWeight C p =
    feasibleInclusion C K 3 * feasibleAPWeight C p +
    (feasibleInclusion C K 2 - feasibleInclusion C K 3) *
      (if p.1 = p.2 then feasibleAPWeight C p else 0) +
    (feasibleInclusion C K 1 - feasibleInclusion C K 2) *
      (if p.1 = r ∧ p.2 = r then feasibleAPWeight C p else 0) +
    (feasibleInclusion C K 2 - feasibleInclusion C K 3) *
      (if p.1 ≠ p.2 ∧ (p.1 = r ∨ p.2 = r) then feasibleAPWeight C p else 0) := by
  rw [feasibleAPInteraction_card]
  by_cases h : p.1 = p.2 <;> by_cases hi : p.1 = r <;> by_cases hj : p.2 = r
  all_goals first
    | (exfalso; apply hj; exact h.symm.trans hi)
    | (exfalso; apply hi; exact h.trans hj)
    | (exfalso; apply h; exact hi.trans hj.symm)
    | (simp [h, hi, hj])
  all_goals try simp [Ne.symm hj]
  all_goals ring

theorem feasibleAPSingleDiagonalMass {K : ℕ} (C : ℕ) (r : Fin K) :
    (∑ p : Fin K × Fin K,
      if p.1 = r ∧ p.2 = r then feasibleAPWeight C p else 0) =
      feasibleAPWeight C (r,r) := by
  classical
  rw [Finset.sum_eq_single (r,r)]
  · simp
  · intro p _ hp
    have hn : ¬ (p.1 = r ∧ p.2 = r) := by
      intro h
      exact hp (Prod.ext h.1 h.2)
    rw [ite_eq_right hn]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem feasibleAPInteraction_mass {K : ℕ} (C : ℕ) (r : Fin K) :
    feasibleAPInteraction C r =
      feasibleInclusion C K 3 * feasibleAPTotalMass C K +
      (feasibleInclusion C K 2 - feasibleInclusion C K 3) * feasibleAPDiagonalMass C K +
      (feasibleInclusion C K 1 - feasibleInclusion C K 2) * feasibleAPWeight C (r,r) +
      (feasibleInclusion C K 2 - feasibleInclusion C K 3) * feasibleAPIncidentMass C r := by
  unfold feasibleAPInteraction
  simp_rw [feasibleAPInteraction_mass_pointwise]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [feasibleAPSingleDiagonalMass]; rfl

theorem feasibleAPWeight_diagonal {K : ℕ} (C : ℕ) (r : Fin K) :
    feasibleAPWeight C (r,r) = 1 / ((C : ℝ) * ((r.val : ℝ) + 1)) := by
  simp [feasibleAPWeight]

end
end NRRGProportionalCutoff
