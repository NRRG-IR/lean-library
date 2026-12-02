import NRRG.Calibration.Feasible.Risk.DegreeRisk

/-! Collection I — Phase III.5F.2A: exact rankwise AP interaction. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

/-- Exact AP interaction coefficient of a specified rank. -/
def feasibleAPInteraction {K : ℕ} (C : ℕ) (r : Fin K) : ℝ :=
  ∑ p : Fin K × Fin K,
    feasibleInclusion C K (({p.1,p.2} : Finset (Fin K)) ∪ {r}).card *
      feasibleAPWeight C p

theorem feasible_ap_fullNRRG_crossMoment_rankwise (C K D : ℕ) (s : ℝ) :
    feasibleCalibrationMean C K (fun R => ap C R * fullCapacityNRRG D s R) =
      ∑ r : Fin K, feasibleAPInteraction C r * feasibleScoreWeight D s r := by
  rw [feasible_ap_fullNRRG_crossMoment_exact, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  unfold feasibleAPInteraction
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem feasibleAPInteraction_card {K : ℕ} (p : Fin K × Fin K) (r : Fin K) :
    (({p.1,p.2} : Finset (Fin K)) ∪ {r}).card =
      if p.1 = p.2 then (if p.1 = r then 1 else 2)
      else (if p.1 = r ∨ p.2 = r then 2 else 3) := by
  rcases p with ⟨i,j⟩
  have hu : ({i,j} : Finset (Fin K)) ∪ {r} = {i,j,r} := by
    ext x
    simp
  rw [hu]
  by_cases hij : i = j
  · subst j
    by_cases hir : i = r
    · subst r
      simp
    · simp [hir, Finset.card_insert_of_notMem]
  · by_cases hir : i = r
    · subst r
      simp [hij, Ne.symm hij, Finset.card_insert_of_notMem]
    · by_cases hjr : j = r
      · subst r
        simp [hij, Finset.card_insert_of_notMem]
      · simp [hij, hir, hjr,
          Finset.card_insert_of_notMem]

theorem feasibleAPInteraction_partition {K : ℕ} (C : ℕ) (r : Fin K) :
    feasibleAPInteraction C r = ∑ p : Fin K × Fin K,
      (if p.1 = p.2 then
        (if p.1 = r then feasibleInclusion C K 1 else feasibleInclusion C K 2)
      else (if p.1 = r ∨ p.2 = r then feasibleInclusion C K 2
        else feasibleInclusion C K 3)) * feasibleAPWeight C p := by
  unfold feasibleAPInteraction
  apply Finset.sum_congr rfl
  intro p _
  rw [feasibleAPInteraction_card]
  split_ifs <;> rfl

end
end NRRGProportionalCutoff
