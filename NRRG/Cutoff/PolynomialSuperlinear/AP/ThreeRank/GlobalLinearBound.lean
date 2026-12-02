import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.FinTripleSum

/-!
# Global linear bound for descending three-rank interactions

The finite-coordinate representation is transferred to nested natural-number
ranges, then bounded using the established largest-rank summation theorem.
-/

namespace NRRGProportionalCutoff
noncomputable section

private def tripleEnvelope (C : ℕ) (b c : ℕ) : ℝ :=
  6 * (1 / ((C : ℝ) * ((b : ℝ) + 1))) *
    (1 / ((C : ℝ) * ((c : ℝ) + 1)))

/-- Convert a sum over `Fin K` into a natural-number range sum. -/
private theorem fin_sum_range_local (K : ℕ) (f : Fin K → ℝ) :
    (∑ i : Fin K, f i) =
      ∑ i ∈ Finset.range K, if h : i < K then f ⟨i, h⟩ else 0 := by
  classical
  have h := Fin.sum_univ_eq_sum_range
    (fun i : ℕ => if hi : i < K then f ⟨i, hi⟩ else 0) K
  calc
    (∑ i : Fin K, f i) =
        ∑ i : Fin K, (if hi : i.val < K then f ⟨i.val, hi⟩ else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [dite_eq_left i.isLt]
    _ = ∑ i ∈ Finset.range K,
          if hi : i < K then f ⟨i, hi⟩ else 0 := h

/-- Restrict a finite ordinal sum to a smaller initial segment. -/
private theorem fin_sum_lt_local (K bound : ℕ) (hbound : bound ≤ K)
    (f : ℕ → ℝ) :
    (∑ i : Fin K, if i.val < bound then f i.val else 0) =
      ∑ i ∈ Finset.range bound, f i := by
  classical
  calc
    _ = ∑ i ∈ Finset.range K, if i < bound then f i else 0 :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < bound then f i else 0) K
    _ = ∑ i ∈ (Finset.range K).filter (fun i => i < bound), f i := by
      rw [Finset.sum_filter]
    _ = ∑ i ∈ Finset.range bound, f i := by
      have heq : (Finset.range K).filter (fun i => i < bound) =
          Finset.range bound := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [heq]

/-- Reindex the increasing finite triples by their natural-number ranks. -/
theorem apThreeRank_nested_fin_eq_ranges (C K : ℕ) :
    (∑ c : Fin K, ∑ b : Fin K, ∑ a : Fin K,
      if a < b ∧ b < c then tripleEnvelope C b.val c.val else 0) =
    ∑ c ∈ Finset.range K, ∑ b ∈ Finset.range c,
      ∑ _a ∈ Finset.range b, tripleEnvelope C b c := by
  classical
  have hinner (b c : Fin K) :
      (∑ a : Fin K, if a < b ∧ b < c then
        tripleEnvelope C b.val c.val else 0) =
      if b < c then (∑ _a ∈ Finset.range b.val,
        tripleEnvelope C b.val c.val) else 0 := by
    by_cases hbc : b < c
    · simpa only [hbc, and_true, ite_true, Fin.lt_def] using
        (fin_sum_lt_local K b.val b.isLt.le
          (fun _ => tripleEnvelope C b.val c.val))
    · simp [hbc]
  simp_rw [hinner]
  rw [fin_sum_range_local]
  apply Finset.sum_congr rfl
  intro c hc
  have hcK : c < K := Finset.mem_range.mp hc
  simp only [dite_eq_left hcK]
  have hmiddle :
      (∑ b : Fin K, if b < (⟨c, hcK⟩ : Fin K) then
        (∑ _a ∈ Finset.range b.val, tripleEnvelope C b.val c) else 0) =
      ∑ b ∈ Finset.range c,
        ∑ _a ∈ Finset.range b, tripleEnvelope C b c := by
    simpa only [Fin.lt_def] using
      (fin_sum_lt_local K c hcK.le
        (fun b => ∑ _a ∈ Finset.range b, tripleEnvelope C b c))
  exact hmiddle

/-- Uniform linear bound on the global descending three-rank mass. -/
theorem apThreeRank_product_global_le_six_div (C K : ℕ)
    (hC : 0 < C) :
    (∑ t ∈ apThreeRankDescendingInteractions K,
      apThreeRankProductWeight C t) ≤
    6 * (K : ℝ) / (C : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ c : Fin K, ∑ b : Fin K, ∑ a : Fin K,
        if a < b ∧ b < c then
          6 * (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) *
            (1 / ((C : ℝ) * ((c.val : ℝ) + 1)))
        else 0 := apThreeRank_product_global_le_nested_fin C K hC
    _ = ∑ c ∈ Finset.range K, ∑ b ∈ Finset.range c,
          ∑ _a ∈ Finset.range b,
            6 * (1 / ((C : ℝ) * ((b : ℝ) + 1))) *
              (1 / ((C : ℝ) * ((c : ℝ) + 1))) := by
                exact apThreeRank_nested_fin_eq_ranges C K
    _ ≤ 6 * (K : ℝ) / (C : ℝ) ^ 2 :=
      apThreeRank_largest_rank_sum_le_six_div C K hC

end
end NRRGProportionalCutoff
