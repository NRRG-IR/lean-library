import NRRG.Calibration.Feasible.Benchmark.GlobalContainment
import NRRG.Calibration.Feasible.Surplus.UniformActualRisk

/-! # Uniform Risk -/

namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

/-- Uniform convergence survives translation and rescaling of the growth parameter. -/
theorem feasibleBenchmarkShift_uniform {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (a : ℕ) {l r : ℝ} (M : ℝ) (_hM : 0 ≤ M)
    (hg : ∀ s, l ≤ s → s ≤ r → |g s| ≤ M)
    (h : ∀ e > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℝ,
      l ≤ s → s ≤ r → |(n : ℝ)*f n s-g s| < e) :
    ∀ e > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℝ,
      l ≤ s → s ≤ r → |(n : ℝ)*f (n+a) s-g s| < e := by
  intro e he
  obtain ⟨N,hN⟩ := h (e/2) (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt (2*(a : ℝ)*M/e)
  refine ⟨max N (max L 1), ?_⟩
  intro n hn s hs ht
  have hnN : N ≤ n+a := by omega
  have hnL : L ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hp : 0 < (n : ℝ)+(a : ℝ) := by
    have : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hlarge : 2*(a : ℝ)*M/e < (n : ℝ)+(a : ℝ) := by
    have hh : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnL
    linarith [Nat.cast_nonneg (α := ℝ) a]
  have hsmall : (a : ℝ)/( (n : ℝ)+(a : ℝ))*M < e/2 := by
    have hh := (div_lt_iff₀ he).mp hlarge
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hp).2
    linarith
  have hratio : (n : ℝ)/((n : ℝ)+(a : ℝ)) ≤ 1 :=
    (div_le_iff₀ hp).2 (by linarith [Nat.cast_nonneg (α := ℝ) a])
  have hh := hN (n+a) hnN s hs ht
  rw [Nat.cast_add] at hh
  have hid : (n : ℝ)*f (n+a) s-g s =
      ((n : ℝ)/((n : ℝ)+(a : ℝ)))*(((n : ℝ)+(a : ℝ))*f (n+a) s-g s) -
      ((a : ℝ)/((n : ℝ)+(a : ℝ)))*g s := by
    field_simp [hp.ne']; ring
  rw [hid]
  have htri := abs_add_le
    (((n : ℝ)/((n : ℝ)+(a : ℝ)))*(((n : ℝ)+(a : ℝ))*f (n+a) s-g s))
    (-(((a : ℝ)/((n : ℝ)+(a : ℝ)))*g s))
  rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ (n : ℝ)/((n : ℝ)+(a : ℝ)) by positivity),
    abs_of_nonneg (show 0 ≤ (a : ℝ)/((n : ℝ)+(a : ℝ)) by positivity)] at htri
  have hfirst := mul_le_mul_of_nonneg_right hratio (abs_nonneg (((n : ℝ)+(a : ℝ))*f (n+a) s-g s))
  have hsecond := mul_le_mul_of_nonneg_left (hg s hs ht)
    (show 0 ≤ (a : ℝ)/((n : ℝ)+(a : ℝ)) by positivity)
  linarith

/-- The limiting surplus risk is bounded on every compact admissible interval. -/
theorem feasibleSurplusRefinedRisk_interval_bound (d : ℕ) {l r : ℝ} (hr : r < 1 / 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, l ≤ s → s ≤ r → |feasibleSurplusRefinedRisk d s| ≤ M := by
  let A := |l|+|r|
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hden : 0 < 1-2*r := by linarith
  have hden' : 0 < 1-r := by linarith
  refine ⟨(1+A)^2/(1-2*r)+1/(1-r)+(d : ℝ)*A, by positivity, ?_⟩
  intro s hs ht
  have hsa : |s| ≤ A := by
    apply abs_le.mpr
    dsimp [A]
    constructor <;> linarith [neg_abs_le l, le_abs_self r, abs_nonneg l, abs_nonneg r]
  have h1 : |1-s| ≤ 1+A := by
    have hh := abs_add_le (1 : ℝ) (-s)
    rw [← sub_eq_add_neg, abs_one, abs_neg] at hh
    linarith
  have hsq : (1-s)^2 ≤ (1+A)^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1+A+|1-s| by positivity)
    nlinarith [sq_abs (1-s)]
  have hp : 0 < 1-2*s := by linarith
  have hp' : 0 < 1-s := by linarith
  have hq : (1-s)^2/(1-2*s) ≤ (1+A)^2/(1-2*r) :=
    (div_le_div_of_nonneg_right hsq hp.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hden (by linarith))
  have hb : 1/(1-s) ≤ 1/(1-r) :=
    div_le_div_of_nonneg_left (by norm_num) hden' (by linarith)
  unfold feasibleSurplusRefinedRisk feasibleRefinedRisk
  have htri := abs_add_le ((1-s)^2/(1-2*s)-1/(1-s)) (-((d : ℝ)*s))
  have htri' := abs_add_le ((1-s)^2/(1-2*s)) (-(1/(1-s)))
  rw [← sub_eq_add_neg, abs_neg, abs_mul (d : ℝ) s, abs_of_nonneg
      (show 0 ≤ (d : ℝ) by positivity)] at htri
  rw [← sub_eq_add_neg, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le),
    abs_of_nonneg (div_nonneg (by norm_num) hp'.le)] at htri'
  have hd := mul_le_mul_of_nonneg_left hsa (Nat.cast_nonneg (α := ℝ) d)
  linarith

theorem feasibleBenchmarkShiftedMSE_uniform (a d : ℕ) {l r : ℝ}
    (hlr : l ≤ r) (hr : r < 1 / 2) :
    ∀ e > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℝ, l ≤ s → s ≤ r →
      |6*(n : ℝ)*(feasibleFullMSE (n+a) (n+a+d) s-feasibleFullMSE (n+a) (n+a+d) 0)-
        feasibleSurplusRefinedRisk d s| < e := by
  obtain ⟨M,hM,hg⟩ := feasibleSurplusRefinedRisk_interval_bound d (l := l) hr
  have h := feasibleBenchmarkShift_uniform (f := fun n s =>
      6*(feasibleFullMSE n (n+d) s-feasibleFullMSE n (n+d) 0))
    a M hM hg (by
      intro e he
      obtain ⟨N,hN⟩ := feasibleFullMSE_surplus_refined_uniform_centered d hlr hr e he
      refine ⟨N, ?_⟩
      intro n hn s hs ht
      simpa only [← mul_assoc, mul_comm (n : ℝ) (6 : ℝ)] using hN n hn s hs ht)
  intro e he
  obtain ⟨N,hN⟩ := h e he
  refine ⟨N, ?_⟩
  intro n hn s hs ht
  simpa only [← mul_assoc, mul_comm (n : ℝ) (6 : ℝ)] using hN n hn s hs ht

theorem feasibleBenchmarkGrowingMSE_uniform {ι : Type*} (B : Finset ι) (hB : B.Nonempty)
    (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D) {l r : ℝ}
    (hlr : l ≤ r) (hr : r < 1 / 2) :
    ∀ e > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℝ, l ≤ s → s ≤ r →
      |feasibleBenchmarkScaledMSE B a D n s -
        feasibleRealSurplusRisk (feasibleBenchmarkMeanFixedSurplus B a D) s| < e := by
  intro e he
  have hq : ∀ q ∈ B, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, l ≤ s → s ≤ r →
      |6*(n : ℝ)*(feasibleFullMSE (n+a q) (n+D) s-feasibleFullMSE (n+a q) (n+D) 0)-
        feasibleSurplusRefinedRisk (D-a q) s| < e/2 := by
    intro q hq
    obtain ⟨N,hN⟩ := feasibleBenchmarkShiftedMSE_uniform (a q) (D-a q) hlr hr (e/2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn
    intro s hs ht
    have heq : n+a q+(D-a q) = n+D := by
      have := ha q hq
      omega
    simpa only [heq] using hN n hn s hs ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (feasibleFiniteEventually B _ hq)
  refine ⟨N, ?_⟩
  intro n hn s hs ht
  let f : ι → ℝ := fun q => 6*(n : ℝ)*(feasibleFullMSE (n+a q) (n+D) s-feasibleFullMSE (n+a q) (n+D)
      0)
  let g : ι → ℝ := fun q => feasibleSurplusRefinedRisk (D-a q) s
  have hg : feasibleBenchmarkMean B g = feasibleRealSurplusRisk
      (feasibleBenchmarkMeanFixedSurplus B a D) s := by
    unfold g feasibleSurplusRefinedRisk feasibleRealSurplusRisk feasibleBenchmarkMeanFixedSurplus
    have heq : (fun q : ι => ((D-a q : ℕ) : ℝ)*s) = (fun q => s*((D-a q : ℕ) : ℝ)) := by
      funext q
      ring
    rw [feasibleBenchmarkMean_reflection B hB, heq, feasibleBenchmarkMean_mul]
    ring
  rw [feasibleBenchmarkScaledMSE_eq_mean, ← hg]
  change |feasibleBenchmarkMean B f-feasibleBenchmarkMean B g| < e
  rw [← feasibleBenchmarkMean_sub]
  have hu : feasibleBenchmarkMean B (fun q => f q-g q) ≤ e/2 := by
    rw [← feasibleBenchmarkMean_const B hB (e/2)]
    apply feasibleBenchmarkMean_mono
    intro q hq
    exact (abs_lt.mp (hN n hn q hq s hs ht)).2.le
  have hd : - (e/2) ≤ feasibleBenchmarkMean B (fun q => f q-g q) := by
    rw [← feasibleBenchmarkMean_const B hB (-(e/2))]
    apply feasibleBenchmarkMean_mono
    intro q hq
    exact (abs_lt.mp (hN n hn q hq s hs ht)).1.le
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end
end NRRGProportionalCutoff
