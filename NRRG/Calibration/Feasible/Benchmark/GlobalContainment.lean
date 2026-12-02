import NRRG.Calibration.Feasible.Benchmark.Containment

/-! # Global Containment -/

namespace NRRGProportionalCutoff
open Filter
open scoped Topology BigOperators
noncomputable section

/-- Centered benchmark MSE at the common first-order scale. -/
def feasibleBenchmarkScaledMSE {ι : Type*} (B : Finset ι)
    (a : ι → ℕ) (D n : ℕ) (s : ℝ) : ℝ :=
  6*(n : ℝ)*(feasibleBenchmarkFullMSE B (feasibleBenchmarkGrowingCapacity a n) (n+D) s -
    feasibleBenchmarkFullMSE B (feasibleBenchmarkGrowingCapacity a n) (n+D) 0)

theorem feasibleBenchmarkScaledMSE_eq_mean {ι : Type*} (B : Finset ι)
    (a : ι → ℕ) (D n : ℕ) (s : ℝ) :
    feasibleBenchmarkScaledMSE B a D n s = feasibleBenchmarkMean B (fun q =>
      6*(n : ℝ)*(feasibleFullMSE (n+a q) (n+D) s - feasibleFullMSE (n+a q) (n+D) 0)) := by
  unfold feasibleBenchmarkScaledMSE feasibleBenchmarkFullMSE feasibleBenchmarkGrowingCapacity
  rw [feasibleBenchmarkMean_mul, feasibleBenchmarkMean_sub]

/-- A lower bound on every summand controls any selected summand from the mean. -/
theorem feasibleBenchmarkMean_selected_upper {ι : Type*} (B : Finset ι)
    {q : ι} (hq : q ∈ B) (f : ι → ℝ) (A M : ℝ)
    (hl : ∀ t ∈ B, -A ≤ f t) (hm : feasibleBenchmarkMean B f ≤ M) :
    f q ≤ (B.card : ℝ)*(M+A)-A := by
  classical
  have hB : B.Nonempty := ⟨q, hq⟩
  have hc : 0 < (B.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hB)
  have hs : (∑ t ∈ B, f t) ≤ M*(B.card : ℝ) := by
    unfold feasibleBenchmarkMean at hm
    exact (div_le_iff₀ hc).mp hm
  have hsingle : f q + A ≤ ∑ t ∈ B, (f t + A) := by
    apply Finset.single_le_sum (f := fun t => f t + A) _ hq
    intro t ht
    linarith [hl t ht]
  rw [Finset.sum_add_distrib] at hsingle
  simp only [Finset.sum_const, nsmul_eq_mul] at hsingle
  linarith

/-- A common lower bound holds simultaneously for all queries and degrees. -/
theorem feasibleBenchmarkGrowingQuery_lower {ι : Type*} (B : Finset ι)
    (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ q ∈ B, ∀ s : ℝ,
      -(24*(D : ℝ)+57) ≤ 6*(n : ℝ)*
        (feasibleFullMSE (n+a q) (n+D) s - feasibleFullMSE (n+a q) (n+D) 0) := by
  apply feasibleFiniteEventually
  intro q hq
  filter_upwards [feasibleBenchmarkShiftedMSE_lower (a q) (D-a q)] with n hn
  intro s
  have he : n+a q+(D-a q) = n+D := by have := ha q hq; omega
  have hh := hn s
  rw [he] at hh
  have hd : ((D-a q : ℕ) : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast Nat.sub_le D (a q)
  linarith

/-- Global compact containment of every bounded refined benchmark MSE sublevel. -/
theorem feasibleBenchmarkGrowingMSE_containment {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D)
    (M : ℝ) :
    ∃ l r : ℝ, l < 0 ∧ 0 < r ∧ r < 1/2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
        feasibleBenchmarkScaledMSE B a D n s ≤ M → l < s ∧ s < r := by
  obtain ⟨q,hq⟩ := hB
  let A : ℝ := 24*(D : ℝ)+57
  let T : ℝ := max 0 ((B.card : ℝ)*(M+A)-A)
  obtain ⟨l,r,hl,hr,hr',hc⟩ := feasibleBenchmarkShiftedMSE_containment
    (a q) (D-a q) T (le_max_left _ _)
  refine ⟨l,r,hl,hr,hr',?_⟩
  filter_upwards [hc, feasibleBenchmarkGrowingQuery_lower B a D ha] with n hn hlow
  intro s hs
  rw [feasibleBenchmarkScaledMSE_eq_mean] at hs
  have hu := feasibleBenchmarkMean_selected_upper B hq
    (fun t => 6*(n : ℝ)*(feasibleFullMSE (n+a t) (n+D) s -
      feasibleFullMSE (n+a t) (n+D) 0)) A M (fun t ht => hlow t ht s) hs
  apply hn s
  have he : n+a q+(D-a q) = n+D := by have := ha q hq; omega
  rw [he]
  exact hu.trans (le_max_right _ _)

end
end NRRGProportionalCutoff
