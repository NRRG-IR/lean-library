import NRRG.Calibration.Feasible.Capacity.ExactCapacity

/-! Collection I — Phase II.8: unified proportional fixed-degree MSE and optimization. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- Optimal limiting fixed-degree risk on the positive feasible proportional domain. -/
def feasibleProportionalRiskFloor (κ : ℝ) : ℝ :=
  if κ < 1 then κ ^ 2 / 80 else 1 / 30

/-- A predicate describing all minimizing fixed degrees. -/
def feasibleProportionalOptimalDegree (κ s : ℝ) : Prop :=
  if κ < 1 then s = feasibleCanonicalDegree κ else s ≤ 1

/-- One convergence theorem covering both proportional regimes. -/
theorem feasibleFullMSE_proportional_limit {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hKC : ∀ᶠ C in atTop, K C ≤ C)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleFullMSE C (K C) s) atTop
      (𝓝 (feasibleSubcapacityRisk κ s)) := by
  rcases lt_or_eq_of_le hκ1 with hlt | he
  · exact feasibleFullMSE_fixed_limit hκ hlt hr
  · subst κ
    rw [feasibleSubcapacityRisk_one]
    exact feasibleFullMSE_capacity_limit hKC hr

/-- Unified lower bound for the limiting risk. -/
theorem feasibleProportionalRisk_lower_bound {κ : ℝ}
    (hκ1 : κ ≤ 1) (s : ℝ) :
    feasibleProportionalRiskFloor κ ≤ feasibleSubcapacityRisk κ s := by
  rcases lt_or_eq_of_le hκ1 with hlt | he
  · simpa only [feasibleProportionalRiskFloor, ite_eq_left hlt] using
      feasibleSubcapacityRisk_lower_bound κ s
  · subst κ
    rw [feasibleSubcapacityRisk_one]
    simpa [feasibleProportionalRiskFloor] using feasibleExactCapacityRisk_lower_bound s

/-- Exact equality characterizes all optimal fixed degrees. -/
theorem feasibleProportionalRisk_eq_floor_iff {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (s : ℝ) :
    feasibleSubcapacityRisk κ s = feasibleProportionalRiskFloor κ ↔
      feasibleProportionalOptimalDegree κ s := by
  rcases lt_or_eq_of_le hκ1 with hlt | he
  · simpa only [feasibleProportionalRiskFloor, feasibleProportionalOptimalDegree,
      ite_eq_left hlt] using feasibleSubcapacityRisk_eq_floor_iff hκ hlt s
  · subst κ
    rw [feasibleSubcapacityRisk_one]
    simpa [feasibleProportionalRiskFloor, feasibleProportionalOptimalDegree] using
      feasibleExactCapacityRisk_eq_floor_iff s

/-- The limiting risk floor is attained in both regimes. -/
theorem feasibleProportionalRisk_attained {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ s : ℝ, feasibleSubcapacityRisk κ s = feasibleProportionalRiskFloor κ := by
  rcases lt_or_eq_of_le hκ1 with hlt | he
  · exact ⟨feasibleCanonicalDegree κ, by
      simpa only [feasibleProportionalRiskFloor, ite_eq_left hlt] using
        feasibleSubcapacityRisk_canonical hκ hlt⟩
  · subst κ
    refine ⟨0, ?_⟩
    apply (feasibleProportionalRisk_eq_floor_iff (κ := 1) (by norm_num) le_rfl 0).2
    norm_num [feasibleProportionalOptimalDegree]

/-- The infimum of the limiting risk is its attained floor. -/
theorem feasibleProportionalRisk_sInf {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    sInf (Set.range (feasibleSubcapacityRisk κ)) = feasibleProportionalRiskFloor κ := by
  obtain ⟨s, hs⟩ := feasibleProportionalRisk_attained hκ hκ1
  have hb : BddBelow (Set.range (feasibleSubcapacityRisk κ)) :=
    ⟨_, fun x ⟨t, ht⟩ => by rw [← ht]; exact feasibleProportionalRisk_lower_bound hκ1 t⟩
  apply le_antisymm
  · rw [← hs]
    exact csInf_le hb ⟨s, rfl⟩
  · exact le_csInf ⟨_, ⟨s, rfl⟩⟩
      (fun x ⟨t, ht⟩ => by rw [← ht]; exact feasibleProportionalRisk_lower_bound hκ1 t)

/-- Global minimizers of the limiting risk, expressed without an infimum. -/
theorem feasibleProportionalRisk_minimizer_iff {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (s : ℝ) :
    (∀ t : ℝ, feasibleSubcapacityRisk κ s ≤ feasibleSubcapacityRisk κ t) ↔
      feasibleProportionalOptimalDegree κ s := by
  rw [← feasibleProportionalRisk_eq_floor_iff hκ hκ1 s]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := feasibleProportionalRisk_attained hκ hκ1
    have hu := h t
    rw [ht] at hu
    exact le_antisymm hu (feasibleProportionalRisk_lower_bound hκ1 s)
  · intro h t
    rw [h]
    exact feasibleProportionalRisk_lower_bound hκ1 t

/-- A fixed degree attains the optimal asymptotic risk exactly when it is optimal. -/
theorem feasibleFullMSE_proportional_optimal_iff {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hKC : ∀ᶠ C in atTop, K C ≤ C)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleFullMSE C (K C) s) atTop
      (𝓝 (feasibleProportionalRiskFloor κ)) ↔
      feasibleProportionalOptimalDegree κ s := by
  have hl := feasibleFullMSE_proportional_limit (s := s) hκ hκ1 hKC hr
  rw [← feasibleProportionalRisk_eq_floor_iff hκ hκ1 s]
  constructor
  · intro h
    exact tendsto_nhds_unique hl h
  · intro h
    rw [← h]
    exact hl

end
end NRRGProportionalCutoff
