import NRRG.Calibration.Feasible.Uniform.ConcentrationMonotonicity

/-! Collection I — Phase III.5F.4B.4D: global boundary separation. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

/-- Any fixed pair of reference degrees with sufficiently large limiting
concentration separates the entire exterior from a prescribed risk sublevel. -/
theorem feasibleRefinedRisk_eventual_containment {a b M : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hb' : b < 1 / 2)
    (hleft : 2 * M + 4 < (1 - a) ^ 2 / (1 - 2 * a))
    (hright : 2 * M + 4 < (1 - b) ^ 2 / (1 - 2 * b)) :
    ∀ᶠ C : ℕ in atTop, ∀ s : ℝ,
      feasibleCenteredAntagonistRisk C s ≤ M → a < s ∧ s < b := by
  have hla := feasibleScaledConcentration_tendsto (s := a) (by linarith)
  have hlb := feasibleScaledConcentration_tendsto (s := b) hb'
  have hqa' : ∀ᶠ C : ℕ in atTop,
      2*M+4 < (C : ℝ) * (harmonic C (2*a) / harmonic C a^2) :=
    hla.eventually (Ioi_mem_nhds hleft)
  have hqb' : ∀ᶠ C : ℕ in atTop,
      2*M+4 < (C : ℝ) * (harmonic C (2*b) / harmonic C b^2) :=
    hlb.eventually (Ioi_mem_nhds hright)
  filter_upwards [hqa', hqb',
    eventually_ge_atTop (1 : ℕ)] with C hqa hqb hC
  have hc : 0 < C := by omega
  intro s hs
  have hq := feasibleHarmonicConcentration_sublevel C hc s M hs
  constructor
  · by_contra hn
    have ho := feasibleHarmonicConcentration_anti C hc ha (le_of_not_gt hn)
    exact (not_lt_of_ge (ho.trans hq)) hqa
  · by_contra hn
    have ho := feasibleHarmonicConcentration_mono C hc hb (le_of_not_gt hn)
    exact (not_lt_of_ge (ho.trans hq)) hqb

/-- Explicit capacity-independent containment interval. -/
theorem feasibleRefinedRisk_compact_containment :
    ∀ᶠ C : ℕ in atTop, ∀ s : ℝ,
      feasibleCenteredAntagonistRisk C s ≤ 1/4 →
        -8 < s ∧ s < 12/25 := by
  exact feasibleRefinedRisk_eventual_containment
    (a := -8) (b := 12/25) (M := 1/4)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Uniform positive risk separation outside the explicit interval. -/
theorem feasibleRefinedRisk_exterior_separation :
    ∀ᶠ C : ℕ in atTop, ∀ s : ℝ,
      s ≤ -8 ∨ 12/25 ≤ s → 1/4 < feasibleCenteredAntagonistRisk C s := by
  filter_upwards [feasibleRefinedRisk_compact_containment] with C hC
  intro s hs
  by_contra hn
  obtain ⟨hl, hr⟩ := hC s (le_of_not_gt hn)
  rcases hs with hs | hs
  · exact (not_lt_of_ge hs) hl
  · exact (not_lt_of_ge hs) hr

/-- Moving degrees with eventual risk below the reference threshold are contained. -/
theorem feasibleRefinedRisk_moving_containment (s : ℕ → ℝ)
    (hs : ∀ᶠ C : ℕ in atTop, feasibleCenteredAntagonistRisk C (s C) ≤ 1 / 4) :
    ∀ᶠ C : ℕ in atTop, -8 < s C ∧ s C < 12/25 := by
  filter_upwards [feasibleRefinedRisk_compact_containment, hs] with C hC h
  exact hC (s C) h

/-- Exact global minimizers of the centered risk are eventually contained. -/
theorem feasibleRefinedRisk_minimizer_containment :
    ∀ᶠ C : ℕ in atTop, ∀ s : ℝ,
      (∀ t : ℝ, feasibleCenteredAntagonistRisk C s ≤
        feasibleCenteredAntagonistRisk C t) → -8 < s ∧ s < 12/25 := by
  filter_upwards [feasibleRefinedRisk_compact_containment,
    eventually_ge_atTop (1 : ℕ)] with C hC hc
  intro s hs
  apply hC s
  have h := hs 0
  rw [feasibleCenteredAntagonistRisk_zero C (by omega)] at h
  linarith

end
end NRRGProportionalCutoff
