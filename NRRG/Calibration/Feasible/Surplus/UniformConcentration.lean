import NRRG.Calibration.Feasible.Surplus.UniformAmplitude

/-! Collection I — Phase III.5F.4D.3A: uniform surplus concentration. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

theorem feasibleSurplusAmplitude_uniform (d : ℕ) {a b : ℝ}
    (hab : a ≤ b) (hb : b < 1) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ C ≥ N, ∀ s : ℝ, a ≤ s → s ≤ b →
      |harmonic (C+d) s / harmonic C s - 1| < e := by
  intro e he
  obtain ⟨J,hJ⟩ := feasibleSurplusAmplitude_refined_uniform d hab hb 1 (by norm_num)
  let M : ℝ := 1+(d : ℝ)*(1-a)
  have hM : 0 < M := by
    have ha : a < 1 := lt_of_le_of_lt hab hb
    dsimp [M]
    positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (M/e)
  refine ⟨max J (max 1 L), ?_⟩
  intro C hC s hs ht
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have h := hJ C (by omega) s hs ht
  let A := harmonic (C+d) s / harmonic C s - 1
  change |(C : ℝ)*A-(d : ℝ)*(1-s)| < 1 at h
  have hd : 0 ≤ (d : ℝ)*(1-s) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hda : (d : ℝ)*(1-s) ≤ (d : ℝ)*(1-a) := by gcongr
  have hbound : |(C : ℝ)*A| < M := by
    calc
      _ ≤ |(C : ℝ)*A-(d : ℝ)*(1-s)| + |(d : ℝ)*(1-s)| := by
        simpa only [sub_add_cancel] using abs_add_le ((C : ℝ)*A-(d : ℝ)*(1-s)) ((d : ℝ)*(1-s))
      _ < M := by rw [abs_of_nonneg hd]; dsimp [M]; linarith
  rw [abs_mul, abs_of_pos hc] at hbound
  have hLC : (L : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show L ≤ C by omega)
  have hMe : M < (C : ℝ)*e := by
    have hh := (div_lt_iff₀ he).1 (lt_of_lt_of_le hL hLC)
    linarith
  by_contra! hn
  have hmul := mul_le_mul_of_nonneg_left hn hc.le
  linarith

theorem feasibleSurplusConcentration_uniform (d : ℕ) {a b : ℝ}
    (hab : a ≤ b) (hb : b < 1 / 2) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ C ≥ N, ∀ s : ℝ, a ≤ s → s ≤ b →
      |(C : ℝ)*(harmonic (C+d) (2*s)/harmonic C s^2) -
        (1-s)^2/(1-2*s)| < e := by
  intro e he
  let M : ℝ := 1+(1-a)^2/(1-2*b)
  have ha : a < 1 := by linarith
  have hden : 0 < 1-2*b := by linarith
  have hM : 0 < M := by dsimp [M]; positivity
  let q : ℝ := min 1 (e/(2*M))
  have hq : 0 < q := by dsimp [q]; exact lt_min (by norm_num) (by positivity)
  obtain ⟨J,hJ⟩ := feasibleScaledConcentration_uniform (a := a) hb (min 1 (e/2)) (lt_min
      (by norm_num) (by positivity))
  obtain ⟨L,hL⟩ := feasibleSurplusAmplitude_uniform d (a := 2*a) (b := 2*b) (by linarith)
      (by linarith) q hq
  refine ⟨max (J+1) L, ?_⟩
  intro C hC s hs ht
  have hc : 0 < C := by omega
  have hp : harmonic C (2*s) ≠ 0 := by
    rw [harmonic_eq_powerSum]
    exact (powerSum_pos hc (2*s)).ne'
  let Q := (C : ℝ)*(harmonic C (2*s)/harmonic C s^2)
  let A := harmonic (C+d) (2*s)/harmonic C (2*s)
  let F := (1-s)^2/(1-2*s)
  have hQ : |Q-F| < min 1 (e/2) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    exact hJ n (by omega) s hs ht
  have hA : |A-1| < q := hL C (by omega) (2*s) (by linarith) (by linarith)
  have hF : 0 ≤ F := by dsimp [F]; exact div_nonneg (sq_nonneg _) (by linarith)
  have hFhi : F ≤ (1-a)^2/(1-2*b) := by
    dsimp [F]
    have hss : 0 < 1-2*s := by linarith
    have hsq : (1-s)^2 ≤ (1-a)^2 := by
      have hh : 0 ≤ (1-a)-(1-s) := by linarith
      nlinarith [mul_nonneg hh (show 0 ≤ (1-a)+(1-s) by linarith)]
    calc
      _ ≤ (1-a)^2/(1-2*s) := div_le_div_of_nonneg_right hsq hss.le
      _ ≤ _ := by
        apply (div_le_div_iff₀ hss hden).2
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hQabs : |Q| ≤ M := by
    have hh := abs_add_le (Q-F) F
    rw [sub_add_cancel, abs_of_nonneg hF] at hh
    have hsmall := lt_of_lt_of_le hQ (min_le_left _ _)
    dsimp [M]
    linarith
  have hid : (C : ℝ)*(harmonic (C+d) (2*s)/harmonic C s^2) = Q*A := by
    dsimp [Q,A]
    field_simp [hp]
  rw [hid]
  change |Q*A-F| < e
  rw [show Q*A-F = Q*(A-1)+(Q-F) by ring]
  have hqE : q ≤ e/(2*M) := min_le_right _ _
  have hprod : M*q ≤ e/2 := by
    have hh := (le_div_iff₀ (show 0 < 2*M by positivity)).1 hqE
    linarith
  calc
    _ ≤ |Q*(A-1)|+|Q-F| := abs_add_le _ _
    _ ≤ M*q+|Q-F| := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul hQabs hA.le (abs_nonneg _) hM.le) (le_refl _)
    _ < e := by linarith [lt_of_lt_of_le hQ (min_le_right _ _)]

end
end NRRGProportionalCutoff
