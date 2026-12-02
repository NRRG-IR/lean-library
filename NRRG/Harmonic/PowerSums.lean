module

public import NRRG.Cutoff.Proportional.Core
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Harmonic power sums

Finite reciprocal-power sums, their real zeta limits, normalization ratios, and uniform bounds.

Part of NRRG Theory, Collection I.
-/

public section

open Filter
open scoped BigOperators Topology

namespace NRRGProportionalCutoff

noncomputable section
@[expose] def powerSum (N : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, ((i : ℝ) + 1) ^ (-s)

@[expose] def realZeta (s : ℝ) : ℝ :=
  ∑' i : ℕ, ((i : ℝ) + 1) ^ (-s)

theorem powerSum_tendsto_realZeta {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N => powerSum N s) atTop (𝓝 (realZeta s)) := by
  have h : Summable (fun i : ℕ => (i : ℝ) ^ (-s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hshift : Summable (fun i : ℕ => ((i : ℝ) + 1) ^ (-s)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h
  exact hshift.hasSum.tendsto_sum_nat

/-- The finite sum uses exactly the rank indexing of the reduction file. -/
theorem powerSum_eq_rank_sum (N : ℕ) (s : ℝ) :
    powerSum N s = ∑ i : Fin N, ((i.val : ℝ) + 1) ^ (-s) := by
  unfold powerSum
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) + 1) ^ (-s)) N).symm

theorem realZeta_pos {s : ℝ} (hs : 1 < s) : 0 < realZeta s := by
  have h : Summable (fun i : ℕ => (i : ℝ) ^ (-s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hshift : Summable (fun i : ℕ => ((i : ℝ) + 1) ^ (-s)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h
  unfold realZeta
  calc
    0 < (((0 : ℕ) : ℝ) + 1) ^ (-s) := by simp
    _ ≤ _ := hshift.le_tsum 0 (fun i _ => Real.rpow_nonneg (by positivity) _)

/-- Squared mass of normalized rank weights in the summable regime. -/
theorem squared_weight_mass_limit {s : ℝ} (hs : 1 < s) {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) :
    Tendsto (fun C => powerSum (K C) (2 * s) / (powerSum C s) ^ 2)
      atTop (𝓝 (realZeta (2 * s) / (realZeta s) ^ 2)) := by
  exact ((powerSum_tendsto_realZeta (by linarith : 1 < 2 * s)).comp hK).div
    ((powerSum_tendsto_realZeta hs).pow 2) (pow_ne_zero 2 (realZeta_pos hs).ne')

/-- Normalization ratio in the summable regime. -/
theorem powerSum_ratio_tendsto_one {s : ℝ} (hs : 1 < s) {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) :
    Tendsto (fun C => powerSum (K C) s / powerSum C s) atTop (𝓝 1) := by
  have hz := (realZeta_pos hs).ne'
  change Tendsto (((fun N => powerSum N s) ∘ K) / (fun N => powerSum N s)) atTop (𝓝 1)
  simpa only [div_self hz] using
    ((powerSum_tendsto_realZeta hs).comp hK).div (powerSum_tendsto_realZeta hs) hz

/-- A common summable majorant for the harmonic normalizer above one. -/
theorem powerSum_uniform_upper (N : ℕ) {a s : ℝ} (ha : 1 < a) (has : a ≤ s) :
    powerSum N s ≤ realZeta a := by
  have h : Summable (fun i : ℕ => (i : ℝ) ^ (-a)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hshift : Summable (fun i : ℕ => ((i : ℝ) + 1) ^ (-a)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h
  calc
    powerSum N s ≤ powerSum N a := by
      unfold powerSum
      apply Finset.sum_le_sum
      intro i _
      exact Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_left (Nat.cast_nonneg i)) (neg_le_neg has)
    _ ≤ realZeta a :=
      hshift.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (by positivity) _)

end
end NRRGProportionalCutoff
