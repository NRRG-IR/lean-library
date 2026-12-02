import NRRG.Calibration.Feasible.Surplus.UniformConcentration

/-! Collection I — Phase III.5F.4D.3B: uniform surplus compensation. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

theorem feasibleSurplusCompensation_transfer (C d : ℕ) (hC : 0 < C) (s : ℝ) :
    feasibleEulerProduct (C+d) s 1 / harmonic C s =
      (feasibleEulerProduct (C+d) s 1 / harmonic (C+d) s) *
        (harmonic (C+d) s / harmonic C s) := by
  have hp : harmonic (C+d) s ≠ 0 := by
    rw [harmonic_eq_powerSum]
    exact (powerSum_pos (by omega) s).ne'
  field_simp [hp]

theorem feasibleSurplusCompensation_uniform (d : ℕ) {a b : ℝ}
    (hab : a ≤ b) (hb : b < 1) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ C ≥ N, ∀ s : ℝ, a ≤ s → s ≤ b →
      |feasibleEulerProduct (C+d) s 1 / harmonic C s - 1/(1-s)| < e := by
  intro e he
  let M : ℝ := 1+1/(1-b)
  have hden : 0 < 1-b := by linarith
  have hM : 0 < M := by dsimp [M]; positivity
  let q : ℝ := min 1 (e/(2*M))
  have hq : 0 < q := by dsimp [q]; exact lt_min (by norm_num) (by positivity)
  obtain ⟨J,hJ⟩ := feasibleHarmonicCompensation_uniform (a := a) hb
    (min 1 (e/2)) (lt_min (by norm_num) (by positivity))
  obtain ⟨L,hL⟩ := feasibleSurplusAmplitude_uniform d hab hb q hq
  refine ⟨max J (max 1 L), ?_⟩
  intro C hC s hs ht
  have hc : 0 < C := by omega
  let B := feasibleEulerProduct (C+d) s 1 / harmonic (C+d) s
  let A := harmonic (C+d) s / harmonic C s
  let F : ℝ := 1/(1-s)
  have hB : |B-F| < min 1 (e/2) := hJ (C+d) (by omega) s hs ht
  have hA : |A-1| < q := hL C (by omega) s hs ht
  have hss : 0 < 1-s := by linarith
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hFhi : F ≤ 1/(1-b) := by
    dsimp [F]
    apply (div_le_div_iff₀ hss hden).2
    linarith
  have hBabs : |B| ≤ M := by
    have hh := abs_add_le (B-F) F
    rw [sub_add_cancel, abs_of_nonneg hF] at hh
    have hsmall := lt_of_lt_of_le hB (min_le_left _ _)
    dsimp [M]
    linarith
  rw [feasibleSurplusCompensation_transfer C d hc s]
  change |B*A-F| < e
  rw [show B*A-F = B*(A-1)+(B-F) by ring]
  have hqE : q ≤ e/(2*M) := min_le_right _ _
  have hprod : M*q ≤ e/2 := by
    have hh := (le_div_iff₀ (show 0 < 2*M by positivity)).1 hqE
    linarith
  calc
    _ ≤ |B*(A-1)|+|B-F| := abs_add_le _ _
    _ ≤ M*q+|B-F| := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul hBabs hA.le (abs_nonneg _) hM.le) (le_refl _)
    _ < e := by linarith [lt_of_lt_of_le hB (min_le_right _ _)]

end
end NRRGProportionalCutoff
