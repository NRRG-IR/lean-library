import NRRG.Calibration.Feasible.Surplus.UniformRisk

/-! # Uniform Actual Risk -/

namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

private def SurplusUC {P : Type*} (f : ℕ → P → ℝ) (g : P → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ C ≥ N, ∀ p, |f C p - g p| < e

private theorem suc_const {P : Type*} {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto f atTop (𝓝 l)) : SurplusUC (fun C (_ : P) => f C) (fun _ => l) := by
  intro e he
  have hh := (Metric.tendsto_nhds.1 h) e he
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  exact ⟨N, fun C hC _ => by simpa only [Real.dist_eq] using hN C hC⟩

private theorem suc_sub {P : Type*} {f h : ℕ → P → ℝ} {g k : P → ℝ}
    (hf : SurplusUC f g) (hh : SurplusUC h k) :
    SurplusUC (fun C p => f C p - h C p) (fun p => g p - k p) := by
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

private theorem suc_mul {P : Type*} {f h : ℕ → P → ℝ} {g k : P → ℝ}
    (hf : SurplusUC f g) (hh : SurplusUC h k)
    (hg : ∃ M : ℝ, ∀ p, |g p| ≤ M) (hk : ∃ M : ℝ, ∀ p, |k p| ≤ M) :
    SurplusUC (fun C p => f C p * h C p) (fun p => g p * k p) := by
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

private theorem suc_add {P : Type*} {f h : ℕ → P → ℝ} {g k : P → ℝ}
    (hf : SurplusUC f g) (hh : SurplusUC h k) :
    SurplusUC (fun C p => f C p + h C p) (fun p => g p + k p) := by
  intro e he
  obtain ⟨N,hN⟩ := hf (e/2) (by positivity)
  obtain ⟨M,hM⟩ := hh (e/2) (by positivity)
  refine ⟨max N M, ?_⟩
  intro C hC p
  have h1 := hN C (by omega) p
  have h2 := hM C (by omega) p
  rw [show f C p + h C p - (g p + k p) = (f C p-g p)+(h C p-k p) by ring]
  linarith [abs_add_le (f C p-g p) (h C p-k p)]

private theorem suc_pair {a b : ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ e > 0, ∃ N : ℕ, ∀ C ≥ N, ∀ s : ℝ, a ≤ s → s ≤ b → |f C s-g s| < e) :
    SurplusUC (fun C (p : Set.Icc a b × Set.Icc a b) => f C p.1 - f C p.2)
      (fun p => g p.1 - g p.2) := by
  apply suc_sub
  · intro e he
    obtain ⟨N,hN⟩ := h e he
    exact ⟨N, fun C hC p => hN C hC p.1 p.1.property.1 p.1.property.2⟩
  · intro e he
    obtain ⟨N,hN⟩ := h e he
    exact ⟨N, fun C hC p => hN C hC p.2 p.2.property.1 p.2.property.2⟩

theorem feasibleFullMSE_surplus_refined_uniform_pairwise (d : ℕ) {a b : ℝ}
    (hab : a ≤ b) (hb : b < 1 / 2) :
    ∀ e > 0, ∃ N : ℕ, ∀ C ≥ N, ∀ s t : ℝ,
      a ≤ s → s ≤ b → a ≤ t → t ≤ b →
      |6*(C : ℝ)*(feasibleFullMSE C (C+d) s - feasibleFullMSE C (C+d) t) -
        (feasibleSurplusRefinedRisk d s - feasibleSurplusRefinedRisk d t)| < e := by
  let P := Set.Icc a b × Set.Icc a b
  have hb' : b < 1 := by linarith
  let A (C : ℕ) (s : ℝ) := harmonic (C+d) s / harmonic C s
  let Q (s : ℝ) := (1-s)^2/(1-2*s)
  let B (s : ℝ) := 1/(1-s)
  have hA : ∀ e > 0, ∃ N : ℕ, ∀ C ≥ N, ∀ s : ℝ, a ≤ s → s ≤ b → |A C s-1| < e :=
    feasibleSurplusAmplitude_uniform d hab hb'
  have hAs : SurplusUC (fun C (p : P) => A C p.1) (fun _ => 1) := by
    intro e he
    obtain ⟨N,hN⟩ := hA e he
    exact ⟨N, fun C hC p => hN C hC p.1 p.1.property.1 p.1.property.2⟩
  have hAt : SurplusUC (fun C (p : P) => A C p.2) (fun _ => 1) := by
    intro e he
    obtain ⟨N,hN⟩ := hA e he
    exact ⟨N, fun C hC p => hN C hC p.2 p.2.property.1 p.2.property.2⟩
  have hsum := suc_add hAs hAt
  have hw0 := suc_mul (suc_const (P := P) ((tendsto_const_nhds (x := (6 : ℝ))).mul
    (feasibleSurplusInclusion_two d))) hsum
    ⟨2, fun _ => by norm_num⟩ ⟨2, fun _ => by norm_num⟩
  have hw1 := suc_sub hw0 (suc_const (P := P) ((tendsto_const_nhds (x := (12 : ℝ))).mul
    (feasibleSurplusReflectedConstant_tendsto d)))
  have hw : SurplusUC (fun C (p : P) => 6*feasibleInclusion C (C+d) 2*(A C p.1+A C p.2)-
      12*(feasibleReflectedAPConstant C (C+d)/(C : ℝ))) (fun _ => 1) := by
    have hn : (6 : ℝ)*(1/3)*(1+1)-12*(1/4) = 1 := by norm_num
    simpa only [hn] using hw1
  have ha := suc_pair (feasibleSurplusAmplitude_refined_uniform d hab hb')
  have hq := suc_pair (feasibleSurplusConcentration_uniform d hab hb)
  have hB := suc_pair (feasibleSurplusCompensation_uniform d hab hb')
  have hj := suc_pair (a := a) (b := b) (f := fun C v =>
      feasibleReflectedAPReciprocal C (C+d)*(harmonic (C+d) (v+1)/harmonic C v)) (g := fun _ =>
      0) (by
    simpa only [sub_zero] using feasibleSurplusReciprocalResidual_uniform d hab hb')
  have hbound (s : Set.Icc a b) : |(s : ℝ)| ≤ |a|+|b| := by
    apply abs_le.mpr
    constructor <;> linarith [s.property.1, s.property.2, neg_abs_le a, le_abs_self b, abs_nonneg a,
        abs_nonneg b]
  have hqbound (s : Set.Icc a b) : |Q s| ≤ (1+|a|+|b|)^2/(1-2*b) := by
    have hd : 0 < 1-2*b := by linarith
    have hs : 0 < 1-2*(s : ℝ) := by linarith [s.property.2]
    have hn : |1-(s : ℝ)| ≤ 1+|a|+|b| := by
      have h := abs_add_le (1 : ℝ) (-(s : ℝ))
      rw [abs_neg, abs_one, ← sub_eq_add_neg] at h
      linarith [hbound s]
    have hsq : (1-(s : ℝ))^2 ≤ (1+|a|+|b|)^2 := by
      nlinarith [abs_nonneg (1-(s : ℝ)), sq_abs (1-(s : ℝ)), mul_nonneg (sub_nonneg.mpr hn)
          (show 0 ≤ 1+|a|+|b|+|1-(s : ℝ)| by positivity)]
    dsimp [Q]
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hs.le)]
    exact (div_le_div_of_nonneg_right hsq hs.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hd (by linarith [s.property.2]))
  have hbbound (s : Set.Icc a b) : |B s| ≤ 1/(1-b) := by
    have hd : 0 < 1-b := by linarith
    have hs : 0 < 1-(s : ℝ) := by linarith [s.property.2]
    dsimp [B]
    rw [abs_of_nonneg (div_nonneg (by norm_num) hs.le)]
    exact div_le_div_of_nonneg_left (by norm_num) hd (by linarith [s.property.2])
  have hqM : ∃ M : ℝ, ∀ p : P, |Q p.1-Q p.2| ≤ M := by
    refine ⟨2*((1+|a|+|b|)^2/(1-2*b)), ?_⟩
    intro p
    have h := abs_add_le (Q p.1) (-Q p.2)
    rw [abs_neg, ← sub_eq_add_neg] at h
    linarith [hqbound p.1, hqbound p.2]
  have hBM : ∃ M : ℝ, ∀ p : P, |B p.1-B p.2| ≤ M := by
    refine ⟨2*(1/(1-b)), ?_⟩
    intro p
    have h := abs_add_le (B p.1) (-B p.2)
    rw [abs_neg, ← sub_eq_add_neg] at h
    linarith [hbbound p.1, hbbound p.2]
  have hq' := suc_mul (suc_const (P := P) (feasibleSurplusConcentrationCoefficient_tendsto d)) hq
    ⟨1, fun _ => by norm_num⟩ hqM
  have hB' := suc_mul (suc_const (P := P) (feasibleSurplusCompensationCoefficient_tendsto d)) hB
    ⟨1, fun _ => by norm_num⟩ hBM
  have hj' := suc_mul (suc_const (P := P) (tendsto_const_nhds (x := (12 : ℝ)))) hj
    ⟨12, fun _ => by norm_num⟩ ⟨0, fun _ => by norm_num⟩
  have haM : ∃ M : ℝ, ∀ p : P, |(d : ℝ)*(1-(p.1 : ℝ))-(d : ℝ)*(1-(p.2 : ℝ))| ≤ M := by
    refine ⟨(d : ℝ)*(b-a), ?_⟩
    intro p
    rw [show (d : ℝ)*(1-(p.1 : ℝ))-(d : ℝ)*(1-(p.2 : ℝ)) = (d : ℝ)*((p.2 : ℝ)-(p.1 : ℝ)) by ring,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    exact abs_le.mpr ⟨by linarith [p.1.property.2,p.2.property.1], by
        linarith [p.1.property.1,p.2.property.2]⟩
  have h := suc_sub (suc_sub (suc_add (suc_mul hw ha ⟨1, fun _ => by norm_num⟩ haM) hq') hB') hj'
  intro e he
  obtain ⟨N,hN⟩ := h e he
  refine ⟨max N 1, ?_⟩
  intro C hC s t hsa hsb hta htb
  have hh := hN C (by omega) (⟨s,hsa,hsb⟩,⟨t,hta,htb⟩)
  have hc : (C : ℝ) ≠ 0 := by exact_mod_cast (by omega : C ≠ 0)
  rw [feasibleFullMSE_reflected_scaled_difference C (C+d) (by omega) s t]
  convert hh using 1
  congr 1
  dsimp [A, Q, B, feasibleSurplusRefinedRisk, feasibleRefinedRisk]
  have hs1 : 1 - s ≠ 0 := by linarith
  have ht1 : 1 - t ≠ 0 := by linarith
  have hs2 : 1 - 2*s ≠ 0 := by linarith
  have ht2 : 1 - 2*t ≠ 0 := by linarith
  field_simp [hc, hs1, ht1, hs2, ht2]; ring

theorem feasibleFullMSE_surplus_refined_uniform_centered (d : ℕ) {a b : ℝ}
    (hab : a ≤ b) (hb : b < 1 / 2) :
    ∀ e > 0, ∃ N : ℕ, ∀ C ≥ N, ∀ s : ℝ, a ≤ s → s ≤ b →
      |6*(C : ℝ)*(feasibleFullMSE C (C+d) s - feasibleFullMSE C (C+d) 0) -
        feasibleSurplusRefinedRisk d s| < e := by
  intro e he
  have h : min a 0 ≤ max b 0 := le_trans (min_le_left a 0) (le_trans hab (le_max_left b 0))
  have hb' : max b 0 < (1/2 : ℝ) := max_lt hb (by norm_num)
  obtain ⟨N,hN⟩ := feasibleFullMSE_surplus_refined_uniform_pairwise d h hb' e he
  refine ⟨N, ?_⟩
  intro C hC s hs ht
  have hh := hN C hC s 0 (le_trans (min_le_left _ _) hs)
    (le_trans ht (le_max_left _ _)) (min_le_right _ _) (le_max_right _ _)
  simpa [show feasibleSurplusRefinedRisk d 0 = 0 by norm_num [feasibleSurplusRefinedRisk,
      feasibleRefinedRisk]] using hh

end
end NRRGProportionalCutoff
