module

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
# Proportional cutoff score definitions

Rank indexing, average precision, harmonic normalization, normalized reciprocal-rank
gain, and normalized rank weights.

Part of NRRG Theory, Collection I.
-/

public section

open Filter
open scoped BigOperators Topology

namespace NRRGProportionalCutoff

noncomputable section
/-- The rank window is indexed from zero. The score uses one-based ranks. -/
@[expose] def rank {K : ℕ} (r : Fin K) : ℝ := (r.val : ℝ) + 1

@[expose] def ap {K : ℕ} (C : ℕ) (hits : Finset (Fin K)) : ℝ :=
  (∑ r ∈ hits, ((hits.filter (fun i => i ≤ r)).card : ℝ) / rank r) / C

@[expose] def harmonic (C : ℕ) (s : ℝ) : ℝ :=
  ∑ r : Fin C, rank r ^ (-s)

@[expose] def nrrg {K : ℕ} (C : ℕ) (s : ℝ) (hits : Finset (Fin K)) : ℝ :=
  (∑ r ∈ hits, rank r ^ (-s)) / harmonic (min C K) s

@[expose] noncomputable def normalizedWeight (C K : ℕ) (s : ℝ) (r : Fin K) :=
  rank r ^ (-s) / harmonic (min C K) s

theorem nrrg_eq_sum_normalizedWeight {K : ℕ} (C : ℕ) (s : ℝ)
    (R : Finset (Fin K)) :
    nrrg C s R = ∑ r ∈ R, normalizedWeight C K s r := by
  simp only [nrrg, normalizedWeight, div_eq_mul_inv, Finset.sum_mul]

end
end NRRGProportionalCutoff
