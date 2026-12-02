import NRRG.Calibration.Feasible.Harmonic.EulerReflection

/-! Collection I — Phase III.5F.3C.2A: weighted-mean convergence. -/
namespace NRRGProportionalCutoff
open Filter
open scoped BigOperators Topology
noncomputable section

theorem feasibleWeightedError_bound (w f : ℕ → ℝ) (L e : ℝ) (N : ℕ)
    (hw : ∀ i, 0 ≤ w i) (he : 0 ≤ e)
    (ht : ∀ i ≥ N, |f i - L| ≤ e) (n : ℕ) (hn : N ≤ n) :
    |∑ i ∈ Finset.range n, w i * (f i - L)| ≤
      |∑ i ∈ Finset.range N, w i * (f i - L)| +
        e * (∑ i ∈ Finset.range n, w i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    exact le_add_of_nonneg_right (mul_nonneg he (Finset.sum_nonneg (fun i _ => hw i)))
  | succ k ih =>
    rw [Nat.add_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hb : |w (N + k) * (f (N + k) - L)| ≤ e * w (N + k) := by
      rw [abs_mul, abs_of_nonneg (hw _), mul_comm e]
      exact mul_le_mul_of_nonneg_left (ht _ (by omega)) (hw _)
    calc
      _ ≤ |∑ i ∈ Finset.range (N + k), w i * (f i - L)| +
          |w (N + k) * (f (N + k) - L)| := abs_add_le _ _
      _ ≤ _ := by
        have hprev := ih (by omega : N ≤ N + k)
        linarith only [hprev, hb]

theorem feasibleWeightedMean_tendsto (w f : ℕ → ℝ) (L : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hW : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, w i) atTop atTop)
    (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, w i * f i) /
      (∑ i ∈ Finset.range n, w i)) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.2
  intro e he
  have htail := Metric.tendsto_nhds.1 hf (e / 2) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 htail
  have ht : ∀ i ≥ N, |f i - L| ≤ e / 2 := by
    intro i hi
    exact le_of_lt (by simpa only [Real.dist_eq] using hN i hi)
  let B : ℝ := |∑ i ∈ Finset.range N, w i * (f i - L)|
  have hlarge : ∀ᶠ n : ℕ in atTop,
      max 1 (2 * B / e + 1) ≤ ∑ i ∈ Finset.range n, w i :=
    (tendsto_atTop.1 hW) _
  filter_upwards [hlarge, eventually_ge_atTop N] with n hn hnn
  let W : ℝ := ∑ i ∈ Finset.range n, w i
  have hp : 0 < W := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hn)
  have hbig : 2 * B / e + 1 ≤ W := (le_max_right _ _).trans hn
  have hB : B < (e / 2) * W := by
    have h := (div_le_iff₀ he).mp (show 2 * B / e ≤ W - 1 by linarith)
    nlinarith
  have hb := feasibleWeightedError_bound w f L (e / 2) N hw (by linarith) ht n hnn
  change |∑ i ∈ Finset.range n, w i * (f i - L)| ≤ B + e / 2 * W at hb
  have hsum : (∑ i ∈ Finset.range n, w i * (f i - L)) =
      (∑ i ∈ Finset.range n, w i * f i) - W * L := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, W]
  rw [hsum] at hb
  rw [Real.dist_eq]
  change |(∑ i ∈ Finset.range n, w i * f i) / W - L| < e
  have hquot : (∑ i ∈ Finset.range n, w i * f i) / W - L =
      ((∑ i ∈ Finset.range n, w i * f i) - W * L) / W := by
    rw [sub_div]
    have hcancel : W * L / W = L := by
      rw [mul_comm W L, mul_div_cancel_right₀ _ (ne_of_gt hp)]
    rw [hcancel]
  rw [hquot, abs_div, abs_of_pos hp]
  apply (div_lt_iff₀ hp).2
  linarith

end
end NRRGProportionalCutoff
