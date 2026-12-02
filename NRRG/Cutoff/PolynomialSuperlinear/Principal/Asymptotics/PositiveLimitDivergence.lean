import NRRG.Cutoff.PolynomialSuperlinear.Principal.Equilibrium.CanonicalDecaySequentialStability

/-! # Positive Limit Divergence -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- A positive finite limit multiplied by a divergent scale diverges. -/
theorem principal_positive_limit_mul_divergent
    {X : Type*} {F : Filter X} (f g : X → ℝ) (L : ℝ)
    (hL : 0 < L) (hf : Tendsto f F (𝓝 L))
    (hg : Tendsto g F atTop) :
    Tendsto (fun x => g x * f x) F atTop := by
  have hh : 0 < L / 2 := by linarith
  have he : ∀ᶠ x in F, L / 2 < f x :=
    hf.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))
  apply tendsto_atTop.2
  intro b
  have hb := (tendsto_atTop.1 hg) (max 0 b / (L / 2))
  filter_upwards [he, hb] with x hx hy
  have hq : 0 ≤ max 0 b / (L / 2) :=
    div_nonneg (le_max_left _ _) hh.le
  have hg0 : 0 ≤ g x := hq.trans hy
  have hm : max 0 b ≤ g x * (L / 2) := (div_le_iff₀ hh).1 hy
  exact (le_max_right 0 b).trans (hm.trans (mul_le_mul_of_nonneg_left hx.le hg0))

/-- Excess polynomial normalization forces divergence. -/
theorem principal_positive_limit_power_divergence
    (f : ℕ → ℝ) (a b L : ℝ) (hab : a < b) (hL : 0 < L)
    (hf : Tendsto (fun C : ℕ => (C : ℝ) ^ a * f C) atTop (𝓝 L)) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ b * f C) atTop atTop := by
  have hg : Tendsto (fun C : ℕ => (C : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  have hm := principal_positive_limit_mul_divergent _ _ L hL hf hg
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  rw [← mul_assoc, ← Real.rpow_add hc]
  have h : b - a + a = b := by ring
  rw [h]

/-- Divergence transfers through an eventual lower bound. -/
theorem principal_divergence_of_eventually_le
    {X : Type*} {F : Filter X} (f g : X → ℝ)
    (hf : Tendsto f F atTop) (h : ∀ᶠ x in F, f x ≤ g x) :
    Tendsto g F atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_atTop.1 hf) b, h] with x hx hy
  exact hx.trans hy

end
end NRRGProportionalCutoff
