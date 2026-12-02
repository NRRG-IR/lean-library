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
# Proportional cutoff risk reduction

Finite mean-square risk, limiting risk profiles, and convergence under a uniform separation gap.

Part of NRRG Theory, Collection I.
-/

public section

open Filter
open scoped BigOperators Topology

namespace NRRGProportionalCutoff

noncomputable section
/-- Uniform hit count on 0,...,C, then uniform rank set of that size.
The intended calibration regime has C ≤ K. -/
@[expose] def finiteMSE (C K : ℕ) (s : ℝ) : ℝ :=
  (∑ m : Fin (C + 1),
    (∑ hits ∈ (Finset.univ : Finset (Fin K)).powersetCard m.val,
      (nrrg C s hits - ap C hits) ^ 2) / (Nat.choose K m.val : ℝ)) /
    ((C : ℝ) + 1)

@[expose] def floorRisk (κ : ℝ) : ℝ := 1 / (30 * κ^2)

/-- The conditional-mean risk after averaging a uniform hit fraction. -/
@[expose] def meanRisk (κ a : ℝ) : ℝ :=
  a^2 / 3 - a / (2 * κ) + 1 / (5 * κ^2)

lemma meanRisk_at_reciprocal {κ : ℝ} (hκ : κ ≠ 0) :
    meanRisk κ (1 / κ) = floorRisk κ := by
  unfold meanRisk floorRisk
  field_simp [hκ]; ring

lemma meanRisk_gap {κ a : ℝ} (hκ : κ ≠ 0) :
    meanRisk κ a - floorRisk κ =
      (a - 1 / κ) ^ 2 / 3 + (a - 1 / κ) / (6 * κ) := by
  unfold meanRisk floorRisk
  field_simp [hκ]; ring

lemma meanRisk_strict {κ a : ℝ} (hκ : 0 < κ) (ha : 1 / κ < a) :
    floorRisk κ < meanRisk κ a := by
  have hd : 0 < a - 1 / κ := sub_pos.mpr ha
  have hterm : 0 < (a - 1 / κ) / (6 * κ) := by positivity
  have hsquare : 0 ≤ (a - 1 / κ) ^ 2 / 3 := by positivity
  have hgap := meanRisk_gap (a := a) (ne_of_gt hκ)
  linarith

/-- Z is the real zeta profile supplied by the harmonic-sum limit. -/
@[expose] def limitingRisk (κ : ℝ) (Z : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 1 then meanRisk κ (κ ^ (-s))
  else floorRisk κ + (1 / (2 * κ) - 1 / (3 * κ^2)) * (Z (2 * s) / (Z s) ^ 2)

lemma limitingRisk_at_one {κ : ℝ} (Z : ℝ → ℝ) (hκ : κ ≠ 0) :
    limitingRisk κ Z 1 = floorRisk κ := by
  unfold limitingRisk
  rw [ite_eq_left le_rfl]
  have hp : κ ^ (-(1 : ℝ)) = 1 / κ := by
    simp [Real.rpow_neg_one, one_div]
  rw [hp]
  exact meanRisk_at_reciprocal hκ

/-- A positive uniform gap away from one forces convergence of
any nonnegative sequence of global minimizers. -/
theorem argmin_convergence_of_uniform_gap
    (risk : ℕ → ℝ → ℝ) (sstar : ℕ → ℝ) (L : ℝ)
    (hstar : ∀ C, 0 ≤ sstar C)
    (hmin : ∀ C s, 0 ≤ s → risk C (sstar C) ≤ risk C s)
    (hbase : Tendsto (fun C => risk C 1) atTop (𝓝 L))
    (hfloor : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ C in atTop, L - ε ≤ risk C (sstar C))
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ C in atTop, ∀ s : ℝ, 0 ≤ s → ε ≤ |s - 1| → L + δ ≤ risk C s) :
    Tendsto sstar atTop (𝓝 1) ∧
      Tendsto (fun C => risk C (sstar C)) atTop (𝓝 L) := by
  constructor
  · apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hgap ε hε
    have hnear := Metric.tendsto_nhds.1 hbase δ hδ
    filter_upwards [hnear, hbound] with C hc hb
    rw [Real.dist_eq] at hc ⊢
    by_contra! hfar
    have hlo := hb (sstar C) (hstar C) hfar
    have hup := hmin C 1 zero_le_one
    have ht := (abs_lt.mp hc).2
    linarith
  · apply Metric.tendsto_nhds.2
    intro ε hε
    have hhalf : 0 < ε / 2 := by positivity
    have hnear := Metric.tendsto_nhds.1 hbase ε hε
    filter_upwards [hnear, hfloor (ε / 2) hhalf] with C hc hf
    rw [Real.dist_eq] at hc ⊢
    have hup := hmin C 1 zero_le_one
    have ht := (abs_lt.mp hc).2
    apply abs_lt.mpr
    constructor
    · linarith
    · linarith

end
end NRRGProportionalCutoff
