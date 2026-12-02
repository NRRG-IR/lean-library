import NRRG.Cutoff.PolynomialSuperlinear.Principal.Equilibrium.CanonicalDecayStability

/-! # Canonical Decay Sequential Stability -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- The loss is nonnegative on the entire real exponent domain. -/
theorem principal_decay_loss_nonnegative (p s : ℝ) (hp : 1 < p) :
    0 ≤ principalDecayRateLoss p s := by
  unfold principalDecayRateLoss
  exact sub_nonneg.mpr (principal_effective_decay_global_bound p s hp)

/-- Vanishing loss eventually excludes the saturated branch. -/
theorem principal_decay_loss_eventually_below_one
    {X : Type*} {F : Filter X} (p : ℝ) (hp : 1 < p) (s : X → ℝ)
    (h : Tendsto (fun x => principalDecayRateLoss p (s x)) F (𝓝 0)) :
    ∀ᶠ x in F, s x < 1 := by
  have hp0 : 0 < p := by linarith
  have hr : 1 / p < 1 := (div_lt_iff₀ hp0).2 (by simpa using hp)
  have hd : 0 < 1 - 1 / p := by linarith
  have he : ∀ᶠ x in F, principalDecayRateLoss p (s x) < 1 - 1 / p :=
    h.eventually (Iio_mem_nhds hd)
  filter_upwards [he] with x hx
  by_contra hn
  rw [principal_decay_loss_above_one p (s x) hp (le_of_not_gt hn)] at hx
  exact (lt_irrefl _) hx

/-- Arbitrary-filter stability: vanishing loss iff canonical convergence. -/
theorem principal_decay_loss_tendsto_zero_iff
    {X : Type*} {F : Filter X} (p : ℝ) (hp : 1 < p) (s : X → ℝ) :
    Tendsto (fun x => principalDecayRateLoss p (s x)) F (𝓝 0) ↔
      Tendsto s F (𝓝 (principalCanonicalEquilibriumExponent p)) := by
  constructor
  · intro h
    have he := principal_decay_loss_eventually_below_one p hp s h
    have hm : 0 < min (p - 1) (1 : ℝ) := lt_min (by linarith) (by norm_num)
    have hn : (2 * min (p - 1) 1 : ℝ) ≠ 0 := by positivity
    have hu : Tendsto (fun x => principalDecayRateLoss p (s x) /
        (2 * min (p - 1) 1)) F (𝓝 0) := by
      simpa only [Pi.div_def, zero_div] using h.div tendsto_const_nhds hn
    have ha : Tendsto (fun x => |s x - principalCanonicalEquilibriumExponent p|)
        F (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      · exact Eventually.of_forall (fun x => abs_nonneg _)
      · filter_upwards [he] with x hx
        exact principal_decay_loss_distance_bound p (s x) hp hx.le
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq] using ha
  · intro h
    have he : ∀ᶠ x in F, s x < 1 :=
      h.eventually (Iio_mem_nhds (principal_canonical_equilibrium_range p hp).2)
    have ha : Tendsto (fun x => |s x - principalCanonicalEquilibriumExponent p|)
        F (𝓝 0) := by
      simpa only [Real.dist_eq] using (tendsto_iff_dist_tendsto_zero.mp h)
    have hu : Tendsto (fun x => 2 * max (p - 1) 1 *
        |s x - principalCanonicalEquilibriumExponent p|) F (𝓝 0) := by
      simpa only [Pi.mul_def, mul_zero] using
        (tendsto_const_nhds (x := (2 * max (p - 1) 1 : ℝ))).mul ha
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall (fun x => principal_decay_loss_nonnegative p (s x) hp)
    · filter_upwards [he] with x hx
      exact (principal_decay_loss_stability p (s x) hp hx.le).2

/-- Optimal effective decay iff convergence to the canonical exponent. -/
theorem principal_effective_decay_tendsto_optimal_iff
    {X : Type*} {F : Filter X} (p : ℝ) (hp : 1 < p) (s : X → ℝ) :
    Tendsto (fun x => principalEffectiveDecayExponent p (s x)) F (𝓝 (p - 1 / p)) ↔
      Tendsto s F (𝓝 (principalCanonicalEquilibriumExponent p)) := by
  rw [← principal_decay_loss_tendsto_zero_iff p hp s]
  constructor
  · intro h
    simpa only [Pi.sub_def, principalDecayRateLoss, sub_self] using
      (tendsto_const_nhds (x := p - 1 / p)).sub h
  · intro h
    simpa only [Pi.sub_def, principalDecayRateLoss, sub_sub_cancel, sub_zero] using
      (tendsto_const_nhds (x := p - 1 / p)).sub h

end
end NRRGProportionalCutoff
