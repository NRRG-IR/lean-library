import NRRG.Calibration.Feasible.Surplus.Consistency

/-! Refined fixed-surplus optimal-value convergence. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

/-- The centered scaled global infimum converges to the canonical refined risk. -/
theorem feasibleFullMSE_surplusOptimalValue_tendsto (d : ℕ) {u : ℝ}
    (hu : 0 < u) (hu' : u < 1 / 2)
    (he : 2 * u * (1 - u) ^ 3 = (1 - 2 * u) ^ 2 * (1 + (d : ℝ) * (1 - u) ^ 2)) :
    Tendsto (fun C : ℕ => 6*(C : ℝ)*
      (feasibleOptimalRisk C (C+d)-feasibleFullMSE C (C+d) 0))
      atTop (𝓝 (feasibleSurplusRefinedRisk d u)) := by
  have hmin : ∀ t : ℝ, t < 1/2 →
      feasibleSurplusRefinedRisk d u ≤ feasibleSurplusRefinedRisk d t := by
    intro t ht
    have hq := feasibleSurplusDegree_quadratic d hu hu' ht he
    have hn : 0 ≤ (1+(d : ℝ)/8)*
        (feasibleRefinedCoordinate t-feasibleRefinedCoordinate u)^2 := by positivity
    linarith
  have hz := hmin 0 (by norm_num)
  rw [show feasibleSurplusRefinedRisk d 0 = 0 by
    norm_num [feasibleSurplusRefinedRisk, feasibleRefinedRisk]] at hz
  obtain ⟨a,b,ha,hb,hb',hc⟩ := feasibleFullMSE_surplus_compact_containment d 1
  let B : ℝ := max u b
  have hB : B < 1/2 := max_lt hu' hb'
  have hab : a ≤ B := le_trans (by linarith : a ≤ b) (le_max_right _ _)
  apply Metric.tendsto_nhds.2
  intro e hep
  obtain ⟨N,hN⟩ := feasibleFullMSE_surplus_refined_uniform_centered d hab hB (e/2) (by positivity)
  filter_upwards [hc, eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with C hC hcap hpos
  have hpC : 0 < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hp : 0 < 6*(C : ℝ) := by positivity
  have hall : ∀ t : ℝ, feasibleSurplusRefinedRisk d u-e/2 ≤
      6*(C : ℝ)*(feasibleFullMSE C (C+d) t-feasibleFullMSE C (C+d) 0) := by
    intro t
    by_cases ht : 6*(C : ℝ)*(feasibleFullMSE C (C+d) t-feasibleFullMSE C (C+d) 0) ≤ 1
    · obtain ⟨hta,htb⟩ := hC t ht
      have hv := hN C hcap t hta.le (le_trans htb.le (le_max_right _ _))
      have hm := hmin t (htb.trans hb')
      linarith [(abs_lt.mp hv).1]
    · linarith
  have hl : feasibleFullMSE C (C+d) 0 +
      (feasibleSurplusRefinedRisk d u-e/2)/(6*(C : ℝ)) ≤ feasibleOptimalRisk C (C+d) := by
    apply le_csInf (Set.range_nonempty _)
    rintro x ⟨t,rfl⟩
    have ht : (feasibleSurplusRefinedRisk d u-e/2)/(6*(C : ℝ)) ≤
        feasibleFullMSE C (C+d) t-feasibleFullMSE C (C+d) 0 := by
      apply (div_le_iff₀ hp).2
      simpa only [mul_comm] using hall t
    linarith
  have hl' := mul_le_mul_of_nonneg_left
    (show (feasibleSurplusRefinedRisk d u-e/2)/(6*(C : ℝ)) ≤
      feasibleOptimalRisk C (C+d)-feasibleFullMSE C (C+d) 0 by linarith) hp.le
  have hcancel : 6*(C : ℝ)*((feasibleSurplusRefinedRisk d u-e/2)/(6*(C : ℝ))) =
      feasibleSurplusRefinedRisk d u-e/2 := by field_simp [hp.ne']
  rw [hcancel] at hl'
  have hbelow : BddBelow (Set.range (feasibleFullMSE C (C+d))) :=
    ⟨0, fun x ⟨t,ht⟩ => by rw [← ht]; exact feasibleFullMSE_nonneg_global C (C+d) t⟩
  have hi : feasibleOptimalRisk C (C+d) ≤ feasibleFullMSE C (C+d) u :=
    csInf_le hbelow ⟨u,rfl⟩
  have hh := mul_le_mul_of_nonneg_left
    (sub_le_sub_right hi (feasibleFullMSE C (C+d) 0)) hp.le
  have hv := hN C hcap u (by linarith) (le_max_left _ _)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith [(abs_lt.mp hv).2]⟩

/-- The canonical degree itself is asymptotically optimal at the refined scale. -/
theorem feasibleFullMSE_surplusCanonical_excess_tendsto (d : ℕ) {u : ℝ}
    (hu : 0 < u) (hu' : u < 1 / 2)
    (he : 2 * u * (1 - u) ^ 3 = (1 - 2 * u) ^ 2 * (1 + (d : ℝ) * (1 - u) ^ 2)) :
    Tendsto (fun C : ℕ => 6*(C : ℝ)*
      (feasibleFullMSE C (C+d) u-feasibleOptimalRisk C (C+d))) atTop (𝓝 0) := by
  have h := (feasibleFullMSE_surplus_refined_centered d hu').sub
    (feasibleFullMSE_surplusOptimalValue_tendsto d hu hu' he)
  rw [sub_self] at h
  convert h using 1
  funext C
  ring

end
end NRRGProportionalCutoff
