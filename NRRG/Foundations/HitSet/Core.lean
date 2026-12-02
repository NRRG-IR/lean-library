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
# Hit-set combinatorics

Finite rank masks, containment counting, and products of containment indicators.

Part of NRRG Theory, Collection I.
-/

public section

open Filter
open scoped BigOperators Topology

namespace NRRGProportionalCutoff

noncomputable section
/-- Number of size-m masks containing a prescribed set of ranks. -/
theorem containing_masks_card {K : ℕ} (m : ℕ) (A : Finset (Fin K)) :
    (((Finset.univ : Finset (Fin K)).powersetCard m).filter
      (fun S => A ⊆ S)).card =
      if A.card ≤ m then (K - A.card).choose (m - A.card) else 0 := by
  classical
  by_cases h : A.card ≤ m
  · rw [ite_eq_left h]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_powersetCard_subset A Finset.univ m
        (Finset.subset_univ A) h)
  · rw [ite_eq_right h]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hm, hsub⟩ := Finset.mem_filter.mp hS
    exact h ((Finset.card_le_card hsub).trans_eq (Finset.mem_powersetCard.mp hm).2)

@[expose] def masks (K m : ℕ) := (Finset.univ : Finset (Fin K)).powersetCard m

theorem containment_mul {K : ℕ} (A B R : Finset (Fin K)) :
    (if A ⊆ R then (1 : ℝ) else 0) * (if B ⊆ R then 1 else 0) =
      if A ∪ B ⊆ R then 1 else 0 := by
  simp only [Finset.union_subset_iff]
  by_cases ha : A ⊆ R <;> by_cases hb : B ⊆ R <;> simp [ha, hb]

end
end NRRGProportionalCutoff
