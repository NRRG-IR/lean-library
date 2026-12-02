import NRRG.Calibration.Feasible.Surplus.RefinedRisk

/-! # Uniform Risk -/

namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

private def UConv {P : Type*} (f : ℕ → P → ℝ) (g : P → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ C ≥ N, ∀ p, |f C p - g p| < e

private theorem uc_const {P : Type*} {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto f atTop (𝓝 l)) : UConv (fun C (_ : P) => f C) (fun _ => l) := by
  intro e he
  have hh := (Metric.tendsto_nhds.1 h) e he
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  exact ⟨N, fun C hC _ => by simpa only [Real.dist_eq] using hN C hC⟩

private theorem uc_sub {P : Type*} {f h : ℕ → P → ℝ} {g k : P → ℝ}
    (hf : UConv f g) (hh : UConv h k) :
    UConv (fun C p => f C p - h C p) (fun p => g p - k p) := by
  intro e he
  obtain ⟨N,hN⟩ := hf (e/2) (by positivity)
  obtain ⟨M,hM⟩ := hh (e/2) (by positivity)
  refine ⟨max N M, ?_⟩
  intro C hC p
  have h1 := hN C (by omega) p
  have h2 := hM C (by omega) p
  rw [show f C p - h C p - (g p - k p) = (f C p-g p)-(h C p-k p) by ring]
  have ht := abs_add_le (f C p-g p) (-(h C p-k p))
  rw [← sub_eq_add_neg, abs_neg] at ht
  linarith

private theorem uc_mul {P : Type*} {f h : ℕ → P → ℝ} {g k : P → ℝ}
    (hf : UConv f g) (hh : UConv h k)
    (hg : ∃ M : ℝ, ∀ p, |g p| ≤ M) (hk : ∃ M : ℝ, ∀ p, |k p| ≤ M) :
    UConv (fun C p => f C p * h C p) (fun p => g p * k p) := by
  obtain ⟨G,hG⟩ := hg
  obtain ⟨K,hK⟩ := hk
  let M := |G|+|K|+2
  have hm : 0 < M := by dsimp [M]; positivity
  intro e he
  let q := min 1 (e/(2*M))
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  obtain ⟨N,hN⟩ := hf q hq
  obtain ⟨L,hL⟩ := hh q hq
  refine ⟨max N L, ?_⟩
  intro C hC p
  have h1 := hN C (by omega) p
  have h2 := hL C (by omega) p
  have hq1 : q ≤ 1 := min_le_left _ _
  have hq2 : q ≤ e/(2*M) := min_le_right _ _
  have hfM : |f C p| ≤ M := by
    have ht := abs_add_le (f C p-g p) (g p)
    rw [sub_add_cancel] at ht
    dsimp [M]
    linarith [hG p, le_abs_self G, abs_nonneg K]
  have hkM : |k p| ≤ M := by
    dsimp [M]
    linarith [hK p, le_abs_self K, abs_nonneg G]
  have hmq : M*q ≤ e/2 := by
    have ht := (le_div_iff₀ (show 0 < 2*M by positivity)).1 hq2
    linarith
  rw [show f C p*h C p-g p*k p = f C p*(h C p-k p)+(f C p-g p)*k p by ring]
  calc
    _ ≤ |f C p*(h C p-k p)|+|(f C p-g p)*k p| := abs_add_le _ _
    _ < M*q+q*M := by
      rw [abs_mul, abs_mul]
      have hleft := mul_le_mul_of_nonneg_right hfM (abs_nonneg (h C p-k p))
      have hright := mul_le_mul_of_nonneg_left hkM (abs_nonneg (f C p-g p))
      have hl := mul_lt_mul_of_pos_left h2 hm
      have hr := mul_lt_mul_of_pos_right h1 hm
      linarith
    _ ≤ e := by linarith [show q*M = M*q by ring]

-- A reusable assembly lemma: all component limits are uniform on the same parameter set.
theorem feasibleSurplusUniformAssembly {P : Type*}
    (w a q b j : ℕ → P → ℝ) (A Q B : P → ℝ)
    (hw : ∀ e > 0, ∃ N : ℕ, ∀ C ≥ N, ∀ p, |w C p - 1| < e)
    (ha : ∀ e > 0, ∃ N : ℕ, ∀ C ≥ N, ∀ p, |a C p - A p| < e)
    (hq : ∀ e > 0, ∃ N : ℕ, ∀ C ≥ N, ∀ p, |q C p - Q p| < e)
    (hb : ∀ e > 0, ∃ N : ℕ, ∀ C ≥ N, ∀ p, |b C p - B p| < e)
    (hj : ∀ e > 0, ∃ N : ℕ, ∀ C ≥ N, ∀ p, |j C p| < e)
    (hA : ∃ M : ℝ, ∀ p, |A p| ≤ M) :
    ∀ e > 0, ∃ N : ℕ, ∀ C ≥ N, ∀ p,
      |w C p*a C p+q C p-b C p-j C p-(A p+Q p-B p)| < e := by
  have hm := uc_mul (f := w) (h := a) (g := fun _ => 1) (k := A)
    hw ha ⟨1, fun _ => by norm_num⟩ hA
  intro e he
  obtain ⟨N,hN⟩ := hm (e/4) (by positivity)
  obtain ⟨L,hL⟩ := hq (e/4) (by positivity)
  obtain ⟨R,hR⟩ := hb (e/4) (by positivity)
  obtain ⟨S,hS⟩ := hj (e/4) (by positivity)
  refine ⟨max (max N L) (max R S), ?_⟩
  intro C hC p
  have h1 := hN C (by omega) p
  have h2 := hL C (by omega) p
  have h3 := hR C (by omega) p
  have h4 := hS C (by omega) p
  simp only [one_mul] at h1
  rw [show w C p*a C p+q C p-b C p-j C p-(A p+Q p-B p) =
    (w C p*a C p-A p)+(q C p-Q p)+(-(b C p-B p))+(-j C p) by ring]
  have ht1 := abs_add_le (w C p*a C p-A p) (q C p-Q p)
  have ht2 := abs_add_le ((w C p*a C p-A p)+(q C p-Q p)) (-(b C p-B p))
  have ht3 := abs_add_le ((w C p*a C p-A p)+(q C p-Q p)+(-(b C p-B p))) (-j C p)
  simp only [abs_neg] at ht2 ht3
  linarith

end
end NRRGProportionalCutoff
