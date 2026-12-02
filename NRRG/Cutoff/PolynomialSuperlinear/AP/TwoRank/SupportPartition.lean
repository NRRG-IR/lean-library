import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.AggregateEvaluation
import NRRG.Cutoff.PolynomialSuperlinear.AP.Support.Factorization

/-!
# Exact partition of the two-rank support class by unordered supports

The support-cardinality-two weight is the sum of its local masses over
all two-element subsets of the finite rank universe. This is an exact
finite partition, without choosing an ordering on the two elements.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- All two-element subsets of the rank universe. -/
def apTwoRankSupports (K : ℕ) : Finset (Finset (Fin K)) :=
  (Finset.univ : Finset (Fin K)).powerset.filter (fun s => s.card = 2)

/-- The mass attached to an arbitrary prescribed support. -/
def apExactSupportMass (C K : ℕ) (s : Finset (Fin K)) : ℝ :=
  ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
    if apPairSupport p q = s then
      rankErrorWeight C (fun _ => 0) p *
        rankErrorWeight C (fun _ => 0) q
    else 0

/-- The unordered two-element supports form an exact partition of the
support-cardinality-two contribution. -/
theorem apSupportClassWeight_two_partition (C K : ℕ) :
    apSupportClassWeight C K 2 =
      ∑ s ∈ apTwoRankSupports K, apExactSupportMass C K s := by
  classical
  let F : Finset (Fin K) → (Fin K × Fin K) → (Fin K × Fin K) → ℝ :=
    fun s p q =>
      if apPairSupport p q = s then
        rankErrorWeight C (fun _ => 0) p *
          rankErrorWeight C (fun _ => 0) q
      else 0
  have hreorder :
      (∑ s ∈ apTwoRankSupports K,
          ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K, F s p q) =
        ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
          ∑ s ∈ apTwoRankSupports K, F s p q := by
    calc
      _ = ∑ p : Fin K × Fin K, ∑ s ∈ apTwoRankSupports K,
            ∑ q : Fin K × Fin K, F s p q := by
              rw [Finset.sum_comm]
      _ = ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
            ∑ s ∈ apTwoRankSupports K, F s p q := by
              apply Finset.sum_congr rfl
              intro p hp
              rw [Finset.sum_comm]
  change (∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
      if (apPairSupport p q).card = 2 then
        rankErrorWeight C (fun _ => 0) p *
          rankErrorWeight C (fun _ => 0) q
      else 0) =
    ∑ s ∈ apTwoRankSupports K,
      ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K, F s p q
  rw [hreorder]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  let s := apPairSupport p q
  let w : ℝ := rankErrorWeight C (fun _ => 0) p *
    rankErrorWeight C (fun _ => 0) q
  change (if s.card = 2 then w else 0) =
    ∑ t ∈ apTwoRankSupports K, if s = t then w else 0
  by_cases h : s.card = 2
  · have hs : s ∈ apTwoRankSupports K := by
      simp [apTwoRankSupports, h]
    rw [Finset.sum_eq_single s]
    · simp [h]
    · intro t ht hts
      simp [Ne.symm hts]
    · intro hnot
      exact False.elim (hnot hs)
  · have hzero : ∀ t ∈ apTwoRankSupports K, s ≠ t := by
      intro t ht heq
      have htcard : t.card = 2 :=
        (Finset.mem_filter.mp ht).2
      rw [heq] at h
      exact h htcard
    simp only [ite_eq_right h]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro t ht
    simp [hzero t ht]

/-- The arbitrary-support mass specializes definitionally to the
previously established local two-rank mass. -/
theorem apExactSupportMass_pair (C K : ℕ) (a b : Fin K) :
    apExactSupportMass C K ({a, b} : Finset (Fin K)) =
      apTwoRankLocalMass C K a b := by
  rfl

end
end NRRGProportionalCutoff
