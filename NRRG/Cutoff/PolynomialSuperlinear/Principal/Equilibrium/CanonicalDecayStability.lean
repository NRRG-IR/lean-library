import NRRG.Cutoff.PolynomialSuperlinear.Principal.Equilibrium.CanonicalDecayUniqueness

/-! # Canonical Decay Stability -/

namespace NRRGProportionalCutoff
noncomputable section

/-- Loss relative to the optimal polynomial decay rate. -/
def principalDecayRateLoss (p s : ℝ) : ℝ :=
  p - 1 / p - principalEffectiveDecayExponent p s

theorem principal_effective_decay_below_equilibrium (p s : ℝ)
    (hp : 1 < p) (hs : s ≤ principalCanonicalEquilibriumExponent p) :
    principalEffectiveDecayExponent p s = 2 * s * (p - 1) := by
  obtain ⟨hl, hu⟩ := principal_canonical_equilibrium_range p hp
  obtain ⟨ho, hd⟩ := principal_canonical_equilibrium_decay p hp
  unfold principalEffectiveDecayExponent
  rw [principal_offDiagonal_decay_below_one p s (hs.trans hu.le)]
  apply min_eq_right
  by_cases hh : s ≤ 1 / 2
  · simp only [principalDiagonalDecayExponent, ite_eq_left hh]
    linarith
  · rw [principal_diagonal_decay_intermediate p s (lt_of_not_ge hh) (lt_of_le_of_lt hs hu)]
    have hm := mul_le_mul_of_nonneg_right hs (show 0 ≤ p - 1 by linarith)
    linarith

theorem principal_effective_decay_above_equilibrium (p s : ℝ)
    (hp : 1 < p) (hs : principalCanonicalEquilibriumExponent p ≤ s)
    (hs1 : s < 1) :
    principalEffectiveDecayExponent p s = p + 1 - 2 * s := by
  obtain ⟨hl, hu⟩ := principal_canonical_equilibrium_range p hp
  obtain ⟨ho, hd⟩ := principal_canonical_equilibrium_decay p hp
  unfold principalEffectiveDecayExponent
  rw [principal_diagonal_decay_intermediate p s (hl.trans_le hs) hs1,
    principal_offDiagonal_decay_below_one p s hs1.le]
  apply min_eq_left
  have hm := mul_le_mul_of_nonneg_right hs (show 0 ≤ p - 1 by linarith)
  linarith

theorem principal_effective_decay_above_one (p s : ℝ)
    (hp : 1 < p) (hs : 1 ≤ s) :
    principalEffectiveDecayExponent p s = p - 1 := by
  unfold principalEffectiveDecayExponent
  rw [principal_diagonal_decay_above_one p s hs]
  unfold principalOffDiagonalDecayExponent
  rw [min_eq_right hs]
  apply min_eq_left
  linarith

theorem principal_decay_loss_below_equilibrium (p s : ℝ)
    (hp : 1 < p) (hs : s ≤ principalCanonicalEquilibriumExponent p) :
    principalDecayRateLoss p s =
      2 * (p - 1) * (principalCanonicalEquilibriumExponent p - s) := by
  unfold principalDecayRateLoss
  rw [principal_effective_decay_below_equilibrium p s hp hs,
    ← (principal_canonical_equilibrium_decay p hp).1]
  ring

theorem principal_decay_loss_above_equilibrium (p s : ℝ)
    (hp : 1 < p) (hs : principalCanonicalEquilibriumExponent p ≤ s)
    (hs1 : s ≤ 1) :
    principalDecayRateLoss p s = 2 * (s - principalCanonicalEquilibriumExponent p) := by
  unfold principalDecayRateLoss
  have he : principalEffectiveDecayExponent p s = p + 1 - 2 * s := by
    rcases lt_or_eq_of_le hs1 with h | h
    · exact principal_effective_decay_above_equilibrium p s hp hs h
    · rw [h, principal_effective_decay_above_one p 1 hp le_rfl]
      ring
  rw [he, ← (principal_canonical_equilibrium_decay p hp).2]
  ring

theorem principal_decay_loss_above_one (p s : ℝ)
    (hp : 1 < p) (hs : 1 ≤ s) :
    principalDecayRateLoss p s = 1 - 1 / p := by
  unfold principalDecayRateLoss
  rw [principal_effective_decay_above_one p s hp hs]
  ring

/-- Two-sided quantitative stability, valid even for negative s, up to s = 1. -/
theorem principal_decay_loss_stability (p s : ℝ)
    (hp : 1 < p) (hs1 : s ≤ 1) :
    2 * min (p - 1) 1 * |s - principalCanonicalEquilibriumExponent p| ≤
      principalDecayRateLoss p s ∧
    principalDecayRateLoss p s ≤
      2 * max (p - 1) 1 * |s - principalCanonicalEquilibriumExponent p| := by
  by_cases hs : s ≤ principalCanonicalEquilibriumExponent p
  · rw [principal_decay_loss_below_equilibrium p s hp hs,
      abs_of_nonpos (sub_nonpos.mpr hs)]
    have hn : 0 ≤ principalCanonicalEquilibriumExponent p - s := sub_nonneg.mpr hs
    have hlow := mul_le_mul_of_nonneg_right (min_le_left (p - 1) (1 : ℝ)) hn
    have hhigh := mul_le_mul_of_nonneg_right (le_max_left (p - 1) (1 : ℝ)) hn
    constructor <;> linarith
  · have h := le_of_not_ge hs
    rw [principal_decay_loss_above_equilibrium p s hp h hs1,
      abs_of_nonneg (sub_nonneg.mpr h)]
    have hn : 0 ≤ s - principalCanonicalEquilibriumExponent p := sub_nonneg.mpr h
    have hlow := mul_le_mul_of_nonneg_right (min_le_right (p - 1) (1 : ℝ)) hn
    have hhigh := mul_le_mul_of_nonneg_right (le_max_right (p - 1) (1 : ℝ)) hn
    constructor <;> linarith

theorem principal_decay_loss_distance_bound (p s : ℝ)
    (hp : 1 < p) (hs1 : s ≤ 1) :
    |s - principalCanonicalEquilibriumExponent p| ≤
      principalDecayRateLoss p s / (2 * min (p - 1) 1) := by
  have hm : 0 < min (p - 1) (1 : ℝ) := lt_min (by linarith) (by norm_num)
  apply (le_div_iff₀ (show 0 < 2 * min (p - 1) 1 by positivity)).2
  have h := (principal_decay_loss_stability p s hp hs1).1
  linarith

end
end NRRGProportionalCutoff
