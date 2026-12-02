import NRRG.Calibration.Feasible.Surplus.Equilibrium

/-! Collection I — Phase III.5F.4D.4B: surplus degree and stability. -/
namespace NRRGProportionalCutoff
noncomputable section

theorem feasibleSurplusRatioRisk_quadratic_strong {d u v : ℝ}
    (hd : 0 ≤ d) (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : -1 < v) (hv1 : v < 1) (he : feasibleSurplusBalance d u = 0) :
    (1+d/8)*(v-u)^2 ≤ feasibleSurplusRatioRisk d v - feasibleSurplusRatioRisk d u := by
  have ha : 0 < 1-u^2 := by nlinarith [mul_pos hu0 (sub_pos.mpr hu1)]
  have hb : 0 < 1-v^2 := by
    nlinarith [mul_pos (show 0 < 1-v by linarith) (show 0 < 1+v by linarith)]
  have hden : 0 < (1-v^2)*(1-u^2)^2 := mul_pos hb (pow_pos ha 2)
  have hn : (1-v^2)*(1-u^2)^2 ≤ 1+u^2+2*u*v := by
    nlinarith only [sq_nonneg (u+v), mul_nonneg (mul_nonneg (sq_nonneg u)
      (show 0 ≤ 2-u^2 by linarith)) hb.le]
  have hbase : 1 ≤ (1+u^2+2*u*v)/((1-v^2)*(1-u^2)^2) := by
    apply (le_div_iff₀ hden).2
    simpa only [one_mul] using hn
  have hp : 0 < (1+v)*(1+u)^2 := mul_pos (by linarith) (pow_pos (by linarith) 2)
  have hu4 : (1+u)^2 ≤ 4 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-u by linarith)
      (show 0 ≤ 3+u by linarith)]
  have h8 : (1+v)*(1+u)^2 ≤ 8 := by
    calc
      (1+v)*(1+u)^2 ≤ 2*(1+u)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ 8 := by linarith
  have ht : d/8 ≤ d/((1+v)*(1+u)^2) := by
    apply (le_div_iff₀ hp).2
    have h := mul_le_mul_of_nonneg_left h8 (show 0 ≤ d/8 by positivity)
    linarith
  rw [feasibleSurplusRatioRisk_gap hu0 hu1 hv0 hv1 he]
  simpa only [mul_comm] using
    (mul_le_mul_of_nonneg_right
      (add_le_add hbase ht) (sq_nonneg (v-u)))

theorem feasibleSurplusRisk_coordinate (d : ℕ) {s : ℝ} (hs : s < 1 / 2) :
    feasibleSurplusRefinedRisk d s = feasibleSurplusRatioRisk (d : ℝ)
        (feasibleRefinedCoordinate s) := by
  unfold feasibleSurplusRefinedRisk feasibleSurplusRatioRisk
  rw [feasibleRefinedRisk_coordinate hs]
  have h := feasibleRefinedInverse_coordinate hs
  unfold feasibleRefinedInverse at h
  rw [mul_div_assoc, h]

theorem feasibleSurplusBalance_degree (d : ℝ) {s : ℝ} (hs : s < 1 / 2) :
    feasibleSurplusBalance d (feasibleRefinedCoordinate s) = 0 ↔
      2*s*(1-s)^3 = (1-2*s)^2*(1+d*(1-s)^2) := by
  have h : 1-s ≠ 0 := by linarith
  unfold feasibleSurplusBalance feasibleRefinedCoordinate
  constructor
  · intro he
    field_simp [h] at he
    nlinarith only [he]
  · intro he
    field_simp [h]
    nlinarith only [he]

theorem feasibleSurplusDegree_quadratic (d : ℕ) {s t : ℝ}
    (hs0 : 0 < s) (hs : s < 1 / 2) (ht : t < 1 / 2)
    (he : 2 * s * (1 - s) ^ 3 = (1 - 2 * s) ^ 2 * (1 + (d : ℝ) * (1 - s) ^ 2)) :
    (1+(d : ℝ)/8)*(feasibleRefinedCoordinate t-feasibleRefinedCoordinate s)^2 ≤
      feasibleSurplusRefinedRisk d t-feasibleSurplusRefinedRisk d s := by
  rw [feasibleSurplusRisk_coordinate d ht, feasibleSurplusRisk_coordinate d hs]
  have hu0 : 0 < feasibleRefinedCoordinate s := div_pos hs0 (by linarith)
  obtain ⟨hv0, hv1⟩ := feasibleRefinedCoordinate_mem ht
  exact feasibleSurplusRatioRisk_quadratic_strong (Nat.cast_nonneg d) hu0
    (feasibleRefinedCoordinate_mem hs).2 hv0 hv1 ((feasibleSurplusBalance_degree (d : ℝ) hs).2 he)

theorem feasibleSurplusDegree_exists (d : ℕ) :
    ∃ s : ℝ, 0 < s ∧ s < 1/2 ∧
      2*s*(1-s)^3 = (1-2*s)^2*(1+(d : ℝ)*(1-s)^2) ∧
      ∀ t : ℝ, t < 1/2 → t ≠ s → feasibleSurplusRefinedRisk d s < feasibleSurplusRefinedRisk d t :=
          by
  obtain ⟨u, hu0, hu1, he⟩ := feasibleSurplusBalance_exists (Nat.cast_nonneg d)
  have hu : -1 < u := by linarith
  let s := feasibleRefinedInverse u
  have hs := feasibleRefinedInverse_mem hu hu1
  have hsu : feasibleRefinedCoordinate s = u := feasibleRefinedCoordinate_inverse hu hu1
  have hs0 : 0 < s := div_pos hu0 (by linarith)
  have hb := (feasibleSurplusBalance_degree (d : ℝ) hs).1 (by rw [hsu]; exact he)
  refine ⟨s, hs0, hs, hb, ?_⟩
  intro t ht hn
  have hne : feasibleRefinedCoordinate t ≠ feasibleRefinedCoordinate s := by
    intro h
    apply hn
    rw [← feasibleRefinedInverse_coordinate ht, h, feasibleRefinedInverse_coordinate hs]
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hq := feasibleSurplusDegree_quadratic d hs0 hs ht hb
  have hpos : 0 < (1+(d : ℝ)/8)*(feasibleRefinedCoordinate t-feasibleRefinedCoordinate s)^2 :=
    mul_pos (by positivity) hp
  linarith

theorem feasibleSurplusDegree_unique_min (d : ℕ) :
    ∃! s : ℝ, s < 1/2 ∧ ∀ t : ℝ, t < 1/2 →
      feasibleSurplusRefinedRisk d s ≤ feasibleSurplusRefinedRisk d t := by
  obtain ⟨s, _, hs, _, hm⟩ := feasibleSurplusDegree_exists d
  refine ⟨s, ⟨hs, ?_⟩, ?_⟩
  · intro t ht
    by_cases h : t = s
    · subst t
      exact le_rfl
    · exact (hm t ht h).le
  · intro t ht
    by_contra h
    exact (not_lt_of_ge (ht.2 s hs)) (hm t ht.1 h)

end
end NRRGProportionalCutoff
