import NRRG.Calibration.Feasible.Surplus.ActualCoercivity

/-! Collection I — Phase III.5F.4D.5A.3: global surplus compact containment. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

/-- Transfer full-cutoff concentration bounds to the capacity prefix. -/
theorem feasibleSurplusConcentration_prefix_le (C d : ℕ) (hC : 0 < C) (s : ℝ) :
    (C : ℝ)*(harmonic C (2*s)/harmonic C s^2) ≤
      ((C+d : ℕ) : ℝ)*(harmonic (C+d) (2*s)/harmonic C s^2) := by
  have hp : 0 < harmonic C (2*s) := by
    rw [harmonic_eq_powerSum]
    exact powerSum_pos hC _
  have hle : harmonic C (2*s) ≤ harmonic (C+d) (2*s) := by
    have h := feasibleSurplusAmplitude_ge_one C d hC (2*s)
    have hh := (le_div_iff₀ hp).mp h
    simpa only [one_mul] using hh
  have hc : (C : ℝ) ≤ ((C+d : ℕ) : ℝ) := by
    exact_mod_cast (show C ≤ C+d by omega)
  exact mul_le_mul hc (div_le_div_of_nonneg_right hle (sq_nonneg _))
    (div_nonneg hp.le (sq_nonneg _)) (by positivity)

/-- Any two sufficiently concentrated reference degrees exclude the exterior. -/
theorem feasibleFullMSE_surplus_eventual_containment (d : ℕ) {a b M : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hb' : b < 1 / 2)
    (hl : 8 * (M + 24 * (d : ℝ) + 56) < (1 - a) ^ 2 / (1 - 2 * a))
    (hr : 8 * (M + 24 * (d : ℝ) + 56) < (1 - b) ^ 2 / (1 - 2 * b)) :
    ∀ᶠ C : ℕ in atTop, ∀ s : ℝ,
      6*(C : ℝ)*(feasibleFullMSE C (C+d) s-feasibleFullMSE C (C+d) 0) ≤ M →
      a < s ∧ s < b := by
  have hla := feasibleScaledConcentration_tendsto (s := a) (by linarith)
  have hlb := feasibleScaledConcentration_tendsto (s := b) hb'
  have hqa : ∀ᶠ C : ℕ in atTop,
      8*(M+24*(d : ℝ)+56) < (C : ℝ)*(harmonic C (2*a)/harmonic C a^2) :=
    hla.eventually (Ioi_mem_nhds hl)
  have hqb : ∀ᶠ C : ℕ in atTop,
      8*(M+24*(d : ℝ)+56) < (C : ℝ)*(harmonic C (2*b)/harmonic C b^2) :=
    hlb.eventually (Ioi_mem_nhds hr)
  filter_upwards [hqa, hqb, feasibleFullMSE_surplus_concentration_sublevel d M,
    eventually_ge_atTop (1 : ℕ)] with C hqa hqb hsub hC
  have hc : 0 < C := by omega
  intro s hs
  have hq := (feasibleSurplusConcentration_prefix_le C d hc s).trans (hsub s hs)
  constructor
  · by_contra hn
    have ho := feasibleHarmonicConcentration_anti C hc ha (le_of_not_gt hn)
    exact (not_lt_of_ge (ho.trans hq)) hqa
  · by_contra hn
    have ho := feasibleHarmonicConcentration_mono C hc hb (le_of_not_gt hn)
    exact (not_lt_of_ge (ho.trans hq)) hqb

/-- Explicit algebraic witnesses for arbitrary concentration thresholds. -/
theorem feasibleSurplusContainment_endpoints (L : ℝ) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ b < 1/2 ∧
      L < (1-a)^2/(1-2*a) ∧ L < (1-b)^2/(1-2*b) := by
  let T := max L 1 + 1
  have hT : 2 ≤ T := by dsimp [T]; linarith [le_max_right L (1 : ℝ)]
  have hLT : L < T := by dsimp [T]; linarith [le_max_left L (1 : ℝ)]
  have hp : 0 < 16*T := by linarith
  have hi : 0 < 1/(16*T) := one_div_pos.mpr hp
  have hj : 1/(16*T) < 1/2 := by
    apply (div_lt_iff₀ hp).2
    linarith
  refine ⟨-4*T, 1/2-1/(16*T), by linarith, by linarith, by linarith, ?_, ?_⟩
  · apply hLT.trans
    apply (lt_div_iff₀ (by linarith : 0 < 1-2*(-4*T))).2
    nlinarith [sq_nonneg T]
  · have he : 1-2*(1/2-1/(16*T)) = 1/(8*T) := by
      ring_nf
    apply hLT.trans
    rw [he]
    apply (lt_div_iff₀ (one_div_pos.mpr (by linarith : 0 < 8*T))).2
    have hh : T*(1/(8*T)) = 1/8 := by
      field_simp [show T ≠ 0 by linarith]
    rw [hh]
    nlinarith [sq_nonneg (1/(16*T))]

/-- Every fixed-surplus actual-risk sublevel is eventually compactly contained. -/
theorem feasibleFullMSE_surplus_compact_containment (d : ℕ) (M : ℝ) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ b < 1/2 ∧
      ∀ᶠ C : ℕ in atTop, ∀ s : ℝ,
        6*(C : ℝ)*(feasibleFullMSE C (C+d) s-feasibleFullMSE C (C+d) 0) ≤ M →
        a < s ∧ s < b := by
  obtain ⟨a,b,ha,hb,hb',hl,hr⟩ :=
    feasibleSurplusContainment_endpoints (8*(M+24*(d : ℝ)+56))
  exact ⟨a,b,ha,hb,hb',feasibleFullMSE_surplus_eventual_containment d ha.le hb.le hb' hl hr⟩

end
end NRRGProportionalCutoff
