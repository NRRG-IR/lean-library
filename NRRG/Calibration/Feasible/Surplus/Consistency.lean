import NRRG.Calibration.Feasible.Surplus.CompactContainment

/-! Collection I — Phase III.5F.4D.5B: global fixed-surplus consistency. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

/-- Global approximate comparisons imply convergence to the canonical degree. -/
theorem feasibleSurplusApproximateMin_degree (d : ℕ) {u : ℝ}
    (hu : 0 < u) (hu' : u < 1 / 2)
    (he : 2 * u * (1 - u) ^ 3 = (1 - 2 * u) ^ 2 * (1 + (d : ℝ) * (1 - u) ^ 2))
    (s : ℕ → ℝ)
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ C : ℕ in atTop, ∀ t : ℝ,
      6*(C : ℝ)*(feasibleFullMSE C (C+d) (s C)-feasibleFullMSE C (C+d) t) ≤ e) :
    Tendsto s atTop (𝓝 u) := by
  obtain ⟨a,b,ha,hb,hb',hcontain⟩ := feasibleFullMSE_surplus_compact_containment d 1
  have hc : ∀ᶠ C : ℕ in atTop, a < s C ∧ s C < b := by
    filter_upwards [hcontain, h 1 (by norm_num)] with C hC hcmp
    exact hC (s C) (hcmp 0)
  let B : ℝ := max u b
  have hB : B < 1/2 := max_lt hu' hb'
  have hab : a ≤ B := le_trans (by linarith : a ≤ b) (le_max_right _ _)
  apply Metric.tendsto_nhds.2
  intro e he'
  let r : ℝ := e/(1-a)
  have hr : 0 < r := div_pos he' (by linarith)
  let δ : ℝ := r^2/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := feasibleFullMSE_surplus_refined_uniform_pairwise d hab hB δ hδ
  filter_upwards [hc, h δ hδ, eventually_ge_atTop N] with C hC hcmp hcap
  have hsu : s C < 1/2 := hC.2.trans hb'
  have hconv := hN C hcap (s C) u hC.1.le
    (le_trans hC.2.le (le_max_right _ _)) (by linarith) (le_max_left _ _)
  have hgap := feasibleSurplusDegree_quadratic d hu hu' hsu he
  let x := feasibleRefinedCoordinate (s C)-feasibleRefinedCoordinate u
  have hweak : x^2 ≤ feasibleSurplusRefinedRisk d (s C)-feasibleSurplusRefinedRisk d u := by
    change (1+(d : ℝ)/8)*x^2 ≤ _ at hgap
    have hh : x^2 ≤ (1+(d : ℝ)/8)*x^2 := by
      calc
        x^2 = 1*x^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d]) (sq_nonneg x)
    exact hh.trans hgap
  have hsq : x^2 < r^2 := by
    have hh := (abs_lt.mp hconv).1
    have ht := hcmp u
    dsimp [δ] at hh ht
    linarith
  have hx : |x| < r := by
    by_contra hn
    have hh := le_of_not_gt hn
    have hp := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ |x|+r by positivity)
    rw [show (|x|-r)*(|x|+r) = |x|^2-r^2 by ring, sq_abs] at hp
    linarith
  have hp : 0 < 1-s C := by linarith
  have hpu : 0 < 1-u := by linarith
  have hid : s C-u = x*((1-s C)*(1-u)) := by
    dsimp [x, feasibleRefinedCoordinate]
    field_simp [hp.ne', hpu.ne']
    ring
  have hbound : (1-s C)*(1-u) ≤ 1-a := by
    calc
      _ ≤ (1-s C)*1 := mul_le_mul_of_nonneg_left (by linarith) hp.le
      _ ≤ 1-a := by linarith [hC.1]
  rw [Real.dist_eq, hid, abs_mul, abs_of_pos (mul_pos hp hpu)]
  calc
    _ ≤ |x| *(1-a) := mul_le_mul_of_nonneg_left hbound (abs_nonneg x)
    _ < r*(1-a) := mul_lt_mul_of_pos_right hx (by linarith)
    _ = e := by dsimp [r]; field_simp [show 1-a ≠ 0 by linarith]

/-- Scaled excess over the global infimum suffices for consistency. -/
theorem feasibleFullMSE_surplusApproximateMin_degree (d : ℕ) {u : ℝ}
    (hu : 0 < u) (hu' : u < 1 / 2)
    (he : 2 * u * (1 - u) ^ 3 = (1 - 2 * u) ^ 2 * (1 + (d : ℝ) * (1 - u) ^ 2))
    (s : ℕ → ℝ)
    (h : Tendsto (fun C : ℕ => (C : ℝ)*
      (feasibleFullMSE C (C+d) (s C)-feasibleOptimalRisk C (C+d))) atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 u) := by
  apply feasibleSurplusApproximateMin_degree d hu hu' he s
  intro e he'
  have hh := Metric.tendsto_nhds.1 h (e/6) (by positivity)
  filter_upwards [hh] with C hC
  intro t
  have hb : BddBelow (Set.range (feasibleFullMSE C (C+d))) :=
    ⟨0, fun x ⟨v,hv⟩ => by rw [← hv]; exact feasibleFullMSE_nonneg_global C (C+d) v⟩
  have hi : feasibleOptimalRisk C (C+d) ≤ feasibleFullMSE C (C+d) t := csInf_le hb ⟨t,rfl⟩
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_left hi (feasibleFullMSE C (C+d) (s C)))
      (show 0 ≤ (C : ℝ) by positivity)
  rw [Real.dist_eq, sub_zero] at hC
  have ha := le_abs_self ((C : ℝ)*(feasibleFullMSE C (C+d) (s C)-feasibleOptimalRisk C (C+d)))
  linarith

/-- The canonical equilibrium attracts every scaled approximate global minimizer. -/
theorem feasibleFullMSE_surplusCanonical_consistency (d : ℕ) :
    ∃ u : ℝ, 0 < u ∧ u < 1/2 ∧
      2*u*(1-u)^3 = (1-2*u)^2*(1+(d : ℝ)*(1-u)^2) ∧
      ∀ s : ℕ → ℝ,
        Tendsto (fun C : ℕ => (C : ℝ)*
          (feasibleFullMSE C (C+d) (s C)-feasibleOptimalRisk C (C+d))) atTop (𝓝 0) →
        Tendsto s atTop (𝓝 u) := by
  obtain ⟨u,hu,hu',he,_⟩ := feasibleSurplusDegree_exists d
  exact ⟨u,hu,hu',he,fun s h => feasibleFullMSE_surplusApproximateMin_degree d hu hu' he s h⟩

end
end NRRGProportionalCutoff
