import NRRG.Calibration.Feasible.Uniform.Harmonic

/-! Collection I — Phase III.5F.4B.2: uniform harmonic compensation. -/
namespace NRRGProportionalCutoff
open Filter
open scoped BigOperators Topology
noncomputable section

theorem feasibleWeightedMean_uniform {P : Type*} (w f : P → ℕ → ℝ)
    (L : P → ℝ) (D : ℕ → ℝ)
    (hw : ∀ p i, 0 ≤ w p i)
    (hD : Tendsto D atTop atTop)
    (hW : ∀ p n, D n ≤ ∑ i ∈ Finset.range n, w p i)
    (hprefix : ∀ N : ℕ, ∃ B : ℝ, ∀ p,
      |∑ i ∈ Finset.range N, w p i * (f p i - L p)| ≤ B)
    (htail : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ i ≥ N, ∀ p,
      |f p i - L p| < e) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, ∀ p,
      |(∑ i ∈ Finset.range n, w p i * f p i) /
        (∑ i ∈ Finset.range n, w p i) - L p| < e := by
  intro e he
  obtain ⟨N, hN⟩ := htail (e/2) (by linarith)
  obtain ⟨B, hB⟩ := hprefix N
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((tendsto_atTop.1 hD) (max 1 (2*B/e+1)))
  refine ⟨max N M, ?_⟩
  intro n hn p
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnM : M ≤ n := (le_max_right _ _).trans hn
  let W : ℝ := ∑ i ∈ Finset.range n, w p i
  have hlarge : max 1 (2*B/e+1) ≤ W := (hM n hnM).trans (hW p n)
  have hp : 0 < W := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlarge)
  have hbig : 2*B/e+1 ≤ W := (le_max_right _ _).trans hlarge
  have hsmall : B < (e/2)*W := by
    have h := (div_le_iff₀ he).mp (show 2*B/e ≤ W-1 by linarith)
    nlinarith
  have hb := feasibleWeightedError_bound (w p) (f p) (L p) (e/2) N
    (hw p) (by linarith) (fun i hi => (hN i hi p).le) n hnN
  have hsum : (∑ i ∈ Finset.range n, w p i * (f p i - L p)) =
      (∑ i ∈ Finset.range n, w p i * f p i) - W * L p := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, W]
  rw [hsum] at hb
  change |(∑ i ∈ Finset.range n, w p i * f p i) / W - L p| < e
  have hquot : (∑ i ∈ Finset.range n, w p i * f p i) / W - L p =
      ((∑ i ∈ Finset.range n, w p i * f p i) - W * L p) / W := by
    rw [sub_div]
    have hc : W * L p / W = L p := by
      rw [mul_comm W (L p), mul_div_cancel_right₀ _ hp.ne']
    rw [hc]
  rw [hquot, abs_div, abs_of_pos hp]
  apply (div_lt_iff₀ hp).2
  have hh := hB p
  change |(∑ i ∈ Finset.range n, w p i * f p i) - W * L p| ≤
    |∑ i ∈ Finset.range N, w p i * (f p i - L p)| + e/2*W at hb
  linarith

theorem feasibleHarmonicCompensation_uniform {a b : ℝ} (hb : b < 1) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℝ, a ≤ s → s ≤ b →
      |feasibleEulerProduct n s 1 / harmonic n s - 1/(1-s)| < e := by
  let P := {s : ℝ // a ≤ s ∧ s ≤ b}
  let w : P → ℕ → ℝ := fun s i => ((i : ℝ)+1)^(-(s : ℝ))
  let f : P → ℕ → ℝ := fun s i => harmonic (i+1) s / ((i : ℝ)+1)^(1-(s : ℝ))
  let L : P → ℝ := fun s => 1/(1-(s : ℝ))
  let D : ℕ → ℝ := fun n => powerSum n b
  have hw : ∀ p i, 0 ≤ w p i := by
    intro p i
    dsimp [w]
    positivity
  have hD : Tendsto D atTop atTop := powerSum_tendsto_atTop_of_le_one hb.le
  have hW : ∀ p n, D n ≤ ∑ i ∈ Finset.range n, w p i := by
    intro p n
    unfold D powerSum
    apply Finset.sum_le_sum
    intro i _
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) i])
        (by linarith [p.property.2])
  have hprefix : ∀ N : ℕ, ∃ B : ℝ, ∀ p : P,
      |∑ i ∈ Finset.range N, w p i * (f p i - L p)| ≤ B := by
    intro N
    let U : ℕ → ℝ := fun i => (1+1/(1-b))/((i : ℝ)+1)^(1-b)+1/((i : ℝ)+1)
    refine ⟨∑ i ∈ Finset.range N, ((i : ℝ)+1)^(-a) * U i, ?_⟩
    intro p
    calc
      _ ≤ ∑ i ∈ Finset.range N, |w p i * (f p i - L p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (hw p i)]
        have h := feasibleHarmonic_scaled_uniform_bound i p.property.2 hb
        have hf : |f p i - L p| ≤ U i := h
        have hweight : w p i ≤ ((i : ℝ)+1)^(-a) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) i])
              (by linarith [p.property.1])
        exact mul_le_mul hweight hf (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have ht : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ i ≥ N, ∀ p : P,
      |f p i - L p| < e := by
    intro e he
    obtain ⟨N, hN⟩ := feasibleHarmonic_scaled_uniform hb e he
    exact ⟨N, fun i hi p => hN i hi p p.property.2⟩
  intro e he
  obtain ⟨N, hN⟩ := feasibleWeightedMean_uniform w f L D hw hD hW hprefix ht e he
  refine ⟨N, ?_⟩
  intro n hn s hs hb'
  let p : P := ⟨s, hs, hb'⟩
  have hterm (i : ℕ) : w p i * f p i = harmonic (i+1) s * ((i : ℝ)+1)^(- (1 : ℝ)) := by
    change ((i : ℝ)+1)^(-s) * (harmonic (i+1) s / ((i : ℝ)+1)^(1-s)) = _
    have hp : 0 < (i : ℝ)+1 := by positivity
    rw [div_eq_mul_inv, ← Real.rpow_neg hp.le]
    calc
      _ = harmonic (i+1) s * (((i : ℝ)+1)^(-s) * ((i : ℝ)+1)^(-(1-s))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hp, show -s + -(1-s) = -(1 : ℝ) by ring]
  have hnum : (∑ i ∈ Finset.range n, w p i * f p i) = feasibleEulerProduct n s 1 := by
    unfold feasibleEulerProduct
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  have hden : (∑ i ∈ Finset.range n, w p i) = harmonic n s := by
    rw [harmonic_eq_powerSum]
    rfl
  have h := hN n hn p
  rw [hnum, hden] at h
  exact h

end
end NRRGProportionalCutoff
