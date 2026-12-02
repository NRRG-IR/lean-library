import NRRG.Calibration.Feasible.Surplus.Improvement

/-! Collection I — Phase III.6C.2: canonical improvement convexity. -/
open Filter Topology
namespace NRRGProportionalCutoff
noncomputable section

theorem feasibleRealSurplusDegree_exists {d : ℝ} (hd : 0 ≤ d) :
    ∃ s : ℝ, 0 < s ∧ s < 1/2 ∧
      feasibleSurplusBalance d (feasibleRefinedCoordinate s) = 0 := by
  obtain ⟨u, hu0, hu1, he⟩ := feasibleSurplusBalance_exists hd
  have hu : -1 < u := by linarith
  refine ⟨feasibleRefinedInverse u, div_pos hu0 (by linarith),
    feasibleRefinedInverse_mem hu hu1, ?_⟩
  rw [feasibleRefinedCoordinate_inverse hu hu1]
  exact he

/-- A canonical selection on nonnegative surplus, extended by zero elsewhere. -/
def feasibleCanonicalSurplusDegree (d : ℝ) : ℝ :=
  if h : 0 ≤ d then Classical.choose (feasibleRealSurplusDegree_exists h) else 0

theorem feasibleCanonicalSurplusDegree_spec {d : ℝ} (hd : 0 ≤ d) :
    0 < feasibleCanonicalSurplusDegree d ∧ feasibleCanonicalSurplusDegree d < 1/2 ∧
      feasibleSurplusBalance d (feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree d)) = 0 :=
          by
  unfold feasibleCanonicalSurplusDegree
  rw [dite_eq_left hd]
  exact Classical.choose_spec (feasibleRealSurplusDegree_exists hd)

def feasibleCanonicalSurplusGain (d : ℝ) : ℝ :=
  feasibleSurplusImprovement d (feasibleCanonicalSurplusDegree d)

theorem feasibleCanonicalSurplusGain_secant {d e : ℝ} (hd : 0 ≤ d) (hde : d < e) :
    feasibleCanonicalSurplusDegree d < (feasibleCanonicalSurplusGain e-feasibleCanonicalSurplusGain
        d)/(e-d) ∧
    (feasibleCanonicalSurplusGain e-feasibleCanonicalSurplusGain d)/(e-d) <
        feasibleCanonicalSurplusDegree e := by
  obtain ⟨hs0, hs, he⟩ := feasibleCanonicalSurplusDegree_spec hd
  obtain ⟨ht0, ht, hf⟩ := feasibleCanonicalSurplusDegree_spec (show 0 ≤ e by linarith)
  exact feasibleSurplusImprovement_secant hd hde hs0 hs ht0 ht he hf

theorem feasibleCanonicalSurplusGain_bounds {d e : ℝ} (hd : 0 ≤ d) (hde : d < e) :
    0 < feasibleCanonicalSurplusGain e-feasibleCanonicalSurplusGain d ∧
    feasibleCanonicalSurplusGain e-feasibleCanonicalSurplusGain d < (e-d)/2 := by
  obtain ⟨hl, hr⟩ := feasibleCanonicalSurplusGain_secant hd hde
  have hp := sub_pos.mpr hde
  have h₁ := (lt_div_iff₀ hp).1 hl
  have h₂ := (div_lt_iff₀ hp).1 hr
  have hs := (feasibleCanonicalSurplusDegree_spec hd).1
  have ht := (feasibleCanonicalSurplusDegree_spec (show 0 ≤ e by linarith)).2.1
  constructor
  · exact lt_trans (mul_pos hs hp) h₁
  · have hm := mul_lt_mul_of_pos_right ht hp
    linarith only [h₂, hm]

theorem feasibleCanonicalSurplusGain_lipschitz {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    |feasibleCanonicalSurplusGain e-feasibleCanonicalSurplusGain d| ≤ (1/2 : ℝ)*|e-d| := by
  rcases lt_trichotomy d e with h | h | h
  · obtain ⟨hp, hb⟩ := feasibleCanonicalSurplusGain_bounds hd h
    rw [abs_of_pos hp, abs_of_pos (sub_pos.mpr h)]
    linarith
  · subst e
    simp
  · obtain ⟨hp, hb⟩ := feasibleCanonicalSurplusGain_bounds he h
    rw [abs_of_neg (show feasibleCanonicalSurplusGain e-feasibleCanonicalSurplusGain d < 0 by
        linarith),
      abs_of_neg (sub_neg.mpr h)]
    linarith

theorem feasibleCanonicalSurplusGain_secant_strictMono {d e f : ℝ}
    (hd : 0 ≤ d) (hde : d < e) (hef : e < f) :
    (feasibleCanonicalSurplusGain e-feasibleCanonicalSurplusGain d)/(e-d) <
      (feasibleCanonicalSurplusGain f-feasibleCanonicalSurplusGain e)/(f-e) :=
  lt_trans (feasibleCanonicalSurplusGain_secant hd hde).2
    (feasibleCanonicalSurplusGain_secant (show 0 ≤ e by linarith) hef).1

/-- Strict chord inequality, equivalent to strict convexity on the half-line. -/
theorem feasibleCanonicalSurplusGain_chord {d e f : ℝ}
    (hd : 0 ≤ d) (hde : d < e) (hef : e < f) :
    (f-d)*feasibleCanonicalSurplusGain e <
      (f-e)*feasibleCanonicalSurplusGain d+(e-d)*feasibleCanonicalSurplusGain f := by
  have h := feasibleCanonicalSurplusGain_secant_strictMono hd hde hef
  have hm := (div_lt_div_iff₀ (sub_pos.mpr hde) (sub_pos.mpr hef)).1 h
  nlinarith only [hm]

theorem feasibleCanonicalSurplusGain_discrete_convex (d : ℕ) :
    0 < feasibleCanonicalSurplusGain ((d : ℝ)+2)-2*feasibleCanonicalSurplusGain ((d : ℝ)+1)+
      feasibleCanonicalSurplusGain (d : ℝ) := by
  have h := feasibleCanonicalSurplusGain_chord (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))
    (show (d : ℝ) < (d : ℝ)+1 by linarith)
    (show (d : ℝ)+1 < (d : ℝ)+2 by linarith)
  nlinarith only [h]

end
end NRRGProportionalCutoff
