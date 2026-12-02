import NRRG.Calibration.Feasible.Benchmark.EventualOptimality

/-! # Finite Grid -/

namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

-- Finite intersection of eventual predicates, without specialized filter lemmas.
theorem feasibleFiniteEventually {ι : Type*} (T : Finset ι)
    (P : ℕ → ι → Prop)
    (h : ∀ t ∈ T, ∀ᶠ n : ℕ in atTop, P n t) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ T, P n t := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact Filter.Eventually.of_forall (by simp)
  | @insert t T ht ih =>
    have h₁ := h t (Finset.mem_insert_self t T)
    have h₂ := ih (fun u hu => h u (Finset.mem_insert_of_mem hu))
    filter_upwards [h₁, h₂] with n hn₁ hn₂
    intro u hu
    rcases Finset.mem_insert.mp hu with he | he
    · subst u
      exact hn₁
    · exact hn₂ u he

theorem feasibleBenchmarkGrowingGrid_eventually_strict {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D)
    (alpha beta : ℝ) (T : Finset ℝ) {s : ℝ} (hs : s < 1 / 2)
    (hT : ∀ t ∈ T, t < 1 / 2)
    (hmin : ∀ t ∈ T, t ≠ s →
      feasibleRealSurplusRisk (beta * feasibleBenchmarkMeanFixedSurplus B a D) s <
      feasibleRealSurplusRisk (beta * feasibleBenchmarkMeanFixedSurplus B a D) t) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ T, t ≠ s →
      feasibleBenchmarkTwoWeightRisk B (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta s <
      feasibleBenchmarkTwoWeightRisk B (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta t :=
          by
  apply feasibleFiniteEventually
  intro t ht
  by_cases he : t = s
  · exact Filter.Eventually.of_forall (fun _ hn => (hn he).elim)
  · filter_upwards [feasibleBenchmarkGrowingTwoWeight_eventually_lt B hB a D ha alpha beta hs
      (hT t ht) (hmin t ht he)] with n hn
    exact fun _ => hn

theorem feasibleBenchmarkGrowingGrid_eventually_unique {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D)
    (alpha beta : ℝ) (T : Finset ℝ) {s : ℝ} (hs : s ∈ T)
    (hT : ∀ t ∈ T, t < 1 / 2)
    (hmin : ∀ t ∈ T, t ≠ s →
      feasibleRealSurplusRisk (beta * feasibleBenchmarkMeanFixedSurplus B a D) s <
      feasibleRealSurplusRisk (beta * feasibleBenchmarkMeanFixedSurplus B a D) t) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ,
      (u ∈ T ∧ ∀ t ∈ T,
        feasibleBenchmarkTwoWeightRisk B (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta u ≤
        feasibleBenchmarkTwoWeightRisk B
            (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta t) ↔ u = s := by
  filter_upwards [feasibleBenchmarkGrowingGrid_eventually_strict B hB a D ha alpha beta T
    (hT s hs) hT hmin] with n hn
  intro u
  constructor
  · rintro ⟨hu, hle⟩
    by_contra he
    exact (not_lt_of_ge (hle s hs)) (hn u hu he)
  · intro he
    subst u
    refine ⟨hs, ?_⟩
    intro t ht
    by_cases he : t = s
    · subst t
      exact le_rfl
    · exact (hn t ht he).le

theorem feasibleBenchmarkGrowingCanonicalGrid_eventually_unique {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D)
    (alpha : ℝ) {beta : ℝ} (hb : 0 ≤ beta) (T : Finset ℝ)
    (hT : ∀ t ∈ T, t < 1 / 2)
    (hs : feasibleCanonicalSurplusDegree (beta * feasibleBenchmarkMeanFixedSurplus B a D) ∈ T) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ,
      (u ∈ T ∧ ∀ t ∈ T,
        feasibleBenchmarkTwoWeightRisk B (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta u ≤
        feasibleBenchmarkTwoWeightRisk B
            (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta t) ↔
      u = feasibleCanonicalSurplusDegree (beta*feasibleBenchmarkMeanFixedSurplus B a D) := by
  apply feasibleBenchmarkGrowingGrid_eventually_unique B hB a D ha alpha beta T hs hT
  intro t ht he
  exact feasibleBenchmarkGrowingEquilibrium_strictMin B a D hb (hT t ht) he

end
end NRRGProportionalCutoff
