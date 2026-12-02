import NRRG.Calibration.Feasible.Refined.Equilibrium

/-! Collection I — Phase III.5F.4A.2: reciprocal-degree equilibrium. -/
namespace NRRGProportionalCutoff
noncomputable section

def feasibleRefinedCoordinate (s : ℝ) : ℝ := s / (1-s)
def feasibleRefinedInverse (u : ℝ) : ℝ := u / (1+u)
def feasibleRefinedReflection (s : ℝ) : ℝ := s / (2*s-1)

theorem feasibleRefinedCoordinate_mem {s : ℝ} (hs : s < 1 / 2) :
    -1 < feasibleRefinedCoordinate s ∧ feasibleRefinedCoordinate s < 1 := by
  unfold feasibleRefinedCoordinate
  have h : 0 < 1-s := by linarith
  constructor
  · apply (lt_div_iff₀ h).2
    linarith
  · apply (div_lt_iff₀ h).2
    linarith

theorem feasibleRefinedInverse_mem {u : ℝ} (hu0 : -1 < u) (hu1 : u < 1) :
    feasibleRefinedInverse u < 1/2 := by
  unfold feasibleRefinedInverse
  apply (div_lt_iff₀ (show 0 < 1+u by linarith)).2
  linarith

theorem feasibleRefinedInverse_coordinate {s : ℝ} (hs : s < 1 / 2) :
    feasibleRefinedInverse (feasibleRefinedCoordinate s) = s := by
  have h : 1-s ≠ 0 := by linarith
  have h' : 1+feasibleRefinedCoordinate s ≠ 0 := by
    have := (feasibleRefinedCoordinate_mem hs).1
    linarith
  unfold feasibleRefinedInverse
  apply (div_eq_iff h').2
  unfold feasibleRefinedCoordinate
  field_simp [h]
  ring

theorem feasibleRefinedCoordinate_inverse {u : ℝ} (hu0 : -1 < u) (hu1 : u < 1) :
    feasibleRefinedCoordinate (feasibleRefinedInverse u) = u := by
  have h : 1+u ≠ 0 := by linarith
  have h' : 1-feasibleRefinedInverse u ≠ 0 := by
    have := feasibleRefinedInverse_mem hu0 hu1
    linarith
  unfold feasibleRefinedCoordinate
  apply (div_eq_iff h').2
  unfold feasibleRefinedInverse
  field_simp [h]
  ring

theorem feasibleRefinedRisk_coordinate {s : ℝ} (hs : s < 1 / 2) :
    feasibleRefinedRisk s = feasibleRefinedRatioRisk (feasibleRefinedCoordinate s) := by
  have h : 1-s ≠ 0 := by linarith
  have h2 : 1-2*s ≠ 0 := by linarith
  have ha : 1-(feasibleRefinedCoordinate s)^2 = (1-2*s)/(1-s)^2 := by
    unfold feasibleRefinedCoordinate
    field_simp [h]
    ring
  rw [feasibleRefinedRisk_eq s hs]
  unfold feasibleRefinedRatioRisk
  rw [ha]
  unfold feasibleRefinedCoordinate
  field_simp [h, h2]

theorem feasibleRefinedBalance_degree {s : ℝ} (hs : s < 1 / 2) :
    feasibleRefinedBalance (feasibleRefinedCoordinate s) = 0 ↔
      2*s*(1-s)^3 = (1-2*s)^2 := by
  have h : 1-s ≠ 0 := by linarith
  have ha : 1-(feasibleRefinedCoordinate s)^2 = (1-2*s)/(1-s)^2 := by
    unfold feasibleRefinedCoordinate
    field_simp [h]
    ring
  unfold feasibleRefinedBalance
  rw [ha]
  unfold feasibleRefinedCoordinate
  constructor
  · intro he
    field_simp [h] at he
    nlinarith only [he]
  · intro he
    field_simp [h]
    nlinarith only [he]

theorem feasibleRefinedDegree_exists :
    ∃ s : ℝ, 0 < s ∧ s < 1/2 ∧ 2*s*(1-s)^3 = (1-2*s)^2 ∧
      ∀ t : ℝ, t < 1/2 → t ≠ s → feasibleRefinedRisk s < feasibleRefinedRisk t := by
  obtain ⟨u, hu0, hu1, he⟩ := feasibleRefinedBalance_exists
  have hu : -1 < u := by linarith
  let s := feasibleRefinedInverse u
  have hs := feasibleRefinedInverse_mem hu hu1
  have hsu : feasibleRefinedCoordinate s = u := feasibleRefinedCoordinate_inverse hu hu1
  have hs0 : 0 < s := div_pos hu0 (by linarith)
  refine ⟨s, hs0, hs, (feasibleRefinedBalance_degree hs).1 (by rw [hsu]; exact he), ?_⟩
  intro t ht hne
  have hv := feasibleRefinedCoordinate_mem ht
  have hn : feasibleRefinedCoordinate t ≠ u := by
    intro h
    apply hne
    rw [← feasibleRefinedInverse_coordinate ht, h]
  rw [feasibleRefinedRisk_coordinate hs, feasibleRefinedRisk_coordinate ht, hsu]
  exact feasibleRefinedRatioRisk_strict_min hu0 hu1 hv.1 hv.2 he hn

theorem feasibleRefinedDegree_unique_min :
    ∃! s : ℝ, s < 1/2 ∧ ∀ t : ℝ, t < 1/2 → feasibleRefinedRisk s ≤ feasibleRefinedRisk t := by
  obtain ⟨s, _, hs, _, hm⟩ := feasibleRefinedDegree_exists
  refine ⟨s, ⟨hs, ?_⟩, ?_⟩
  · intro t ht
    by_cases h : t = s
    · subst t
      exact le_rfl
    · exact (hm t ht h).le
  · intro t ht
    by_contra h
    exact (not_lt_of_ge (ht.2 s hs)) (hm t ht.1 h)

theorem feasibleRefinedReflection_eq {s : ℝ} (hs : s < 1 / 2) :
    feasibleRefinedReflection s = feasibleRefinedInverse (-feasibleRefinedCoordinate s) := by
  have h : 1-s ≠ 0 := by linarith
  have h2 : 2*s-1 ≠ 0 := by linarith
  have h3 : 1 + -feasibleRefinedCoordinate s ≠ 0 := by
    have := (feasibleRefinedCoordinate_mem hs).2
    linarith
  unfold feasibleRefinedReflection feasibleRefinedInverse
  apply (eq_div_iff h3).2
  unfold feasibleRefinedCoordinate
  have hd : 1 + -(s / (1-s)) = (1-2*s)/(1-s) := by
    apply (eq_div_iff h).2
    rw [add_mul, neg_mul, div_mul_cancel₀ _ h]
    ring
  rw [hd, ← neg_div]
  rw [div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero h2 h) h).2
  ring

theorem feasibleRefinedReflection_mem {s : ℝ} (hs : s < 1 / 2) :
    feasibleRefinedReflection s < 1/2 := by
  rw [feasibleRefinedReflection_eq hs]
  obtain ⟨ha, hb⟩ := feasibleRefinedCoordinate_mem hs
  exact feasibleRefinedInverse_mem (by linarith) (by linarith)

theorem feasibleRefinedReflection_coordinate {s : ℝ} (hs : s < 1 / 2) :
    feasibleRefinedCoordinate (feasibleRefinedReflection s) = -feasibleRefinedCoordinate s := by
  rw [feasibleRefinedReflection_eq hs]
  obtain ⟨ha, hb⟩ := feasibleRefinedCoordinate_mem hs
  exact feasibleRefinedCoordinate_inverse (by linarith) (by linarith)

theorem feasibleRefinedReflection_involution {s : ℝ} (hs : s < 1 / 2) :
    feasibleRefinedReflection (feasibleRefinedReflection s) = s := by
  rw [feasibleRefinedReflection_eq (feasibleRefinedReflection_mem hs),
    feasibleRefinedReflection_coordinate hs, neg_neg, feasibleRefinedInverse_coordinate hs]

theorem feasibleRefinedReflection_risk {s : ℝ} (hs : s < 1 / 2) :
    feasibleRefinedRisk (feasibleRefinedReflection s) - feasibleRefinedRisk s = 2*s/(1-s) := by
  rw [feasibleRefinedRisk_coordinate (feasibleRefinedReflection_mem hs),
    feasibleRefinedReflection_coordinate hs, feasibleRefinedRisk_coordinate hs]
  unfold feasibleRefinedRatioRisk
  rw [neg_sq]
  unfold feasibleRefinedCoordinate
  ring

end
end NRRGProportionalCutoff
