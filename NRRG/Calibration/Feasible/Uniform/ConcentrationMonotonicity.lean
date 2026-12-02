import NRRG.Calibration.Feasible.Harmonic.Coercivity

/-! Collection I — Phase III.5F.4B.4C: discrete concentration order. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

/-- Weighted Chebyshev inequality, expressed without division. -/
theorem feasibleWeightedChebyshev (n : ℕ) (p f g : ℕ → ℝ)
    (hp : ∀ i ∈ Finset.range n, 0 ≤ p i)
    (hfg : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
      0 ≤ (f i - f j) * (g i - g j)) :
    (∑ i ∈ Finset.range n, p i*f i) * (∑ i ∈ Finset.range n, p i*g i) ≤
      (∑ i ∈ Finset.range n, p i) * (∑ i ∈ Finset.range n, p i*f i*g i) := by
  let S := Finset.range n
  have h : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, p i*p j*((f i-f j)*(g i-g j)) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (hp i hi) (hp j hj)) (hfg i hi j hj)
  have he : (∑ i ∈ S, ∑ j ∈ S, p i*p j*((f i-f j)*(g i-g j))) =
      2*((∑ i ∈ S, p i)*(∑ i ∈ S, p i*f i*g i) -
        (∑ i ∈ S, p i*f i)*(∑ i ∈ S, p i*g i)) := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S,
          (p i*f i*g i*p j - p i*f i*(p j*g j) -
            p i*g i*(p j*f j) + p i*(p j*f j*g j)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]
        ring
  rw [he] at h
  change (∑ i ∈ S, p i*f i)*(∑ i ∈ S, p i*g i) ≤
    (∑ i ∈ S, p i)*(∑ i ∈ S, p i*f i*g i)
  linarith only [h]

private theorem concentration_order_aux (C : ℕ) (hC : 0 < C) (s d : ℝ)
    (h : (0 ≤ s ∧ 0 ≤ d) ∨ (s ≤ 0 ∧ d ≤ 0)) :
    harmonic C (2*s) / harmonic C s^2 ≤
      harmonic C (2*(s+d)) / harmonic C (s+d)^2 := by
  let w (u : ℝ) (i : ℕ) := ((i : ℝ)+1)^(-u)
  have hw (u v : ℝ) (i : ℕ) : w u i*w v i = w (u+v) i := by
    dsimp [w]
    rw [← Real.rpow_add (show 0 < (i : ℝ)+1 by positivity)]
    congr 1
    ring
  have hs (u : ℝ) : (∑ i ∈ Finset.range C, w u i) = harmonic C u := by
    rw [harmonic_eq_powerSum, powerSum]
  have hm (u : ℝ) (hu : 0 ≤ u) : Antitone (w u) := by
    intro i j hij
    dsimp [w]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    have hc : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    linarith only [hc]
  have hn (u : ℝ) (hu : u ≤ 0) : Monotone (w u) := by
    intro i j hij
    dsimp [w]
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    have hc : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    linarith only [hc]
  have hc := feasibleWeightedChebyshev C (w s) (w s) (w d)
    (fun i _ => by dsimp [w]; positivity) (by
      intro i _ j _
      rcases h with ⟨hs0, hd0⟩ | ⟨hs0, hd0⟩
      · rcases le_total i j with hij | hji
        · exact mul_nonneg (sub_nonneg.mpr (hm s hs0 hij)) (sub_nonneg.mpr (hm d hd0 hij))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm s hs0 hji))
            (sub_nonpos.mpr (hm d hd0 hji))
      · rcases le_total i j with hij | hji
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hn s hs0 hij))
            (sub_nonpos.mpr (hn d hd0 hij))
        · exact mul_nonneg (sub_nonneg.mpr (hn s hs0 hji)) (sub_nonneg.mpr (hn d hd0 hji)))
  simp only [hw, hs] at hc
  rw [show s+s = 2*s by ring] at hc
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range C) (w s) (w (s+d))
  have hsq (u : ℝ) (i : ℕ) : w u i^2 = w (2*u) i := by
    rw [pow_two, hw, show u+u = 2*u by ring]
  simp only [hw, hsq, hs] at hh
  rw [show 2*s+d = s+(s+d) by ring] at hc
  have pos (u : ℝ) : 0 < harmonic C u := by
    rw [harmonic_eq_powerSum]
    exact powerSum_pos hC u
  -- Compare the two positive ratios, then square and use Cauchy–Schwarz.
  have hratio : harmonic C (s+d) / harmonic C s ≤
      harmonic C (s+(s+d)) / harmonic C (2*s) := by
    apply (div_le_div_iff₀ (pos s) (pos (2*s))).2
    nlinarith only [hc]
  have hsqratio : (harmonic C (s+d) / harmonic C s)^2 ≤
      (harmonic C (s+(s+d)) / harmonic C (2*s))^2 := by
    rw [pow_two, pow_two]
    exact mul_le_mul hratio hratio
      (div_nonneg (pos _).le (pos _).le) (div_nonneg (pos _).le (pos _).le)
  rw [div_pow, div_pow] at hsqratio
  have hcs : harmonic C (s+(s+d))^2 / harmonic C (2*s)^2 ≤
      harmonic C (2*(s+d)) / harmonic C (2*s) := by
    apply (div_le_div_iff₀ (pow_pos (pos _) 2) (pos _)).2
    calc
      _ ≤ (harmonic C (2*s)*harmonic C (2*(s+d)))*harmonic C (2*s) :=
        mul_le_mul_of_nonneg_right hh (pos _).le
      _ = _ := by ring
  have hf := hsqratio.trans hcs
  have hf' := (div_le_div_iff₀ (pow_pos (pos _) 2) (pos _)).mp hf
  apply (div_le_div_iff₀ (pow_pos (pos _) 2) (pow_pos (pos _) 2)).2
  simpa only [mul_comm] using hf'

theorem feasibleHarmonicConcentration_mono (C : ℕ) (hC : 0 < C)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (C : ℝ)*(harmonic C (2*s)/harmonic C s^2) ≤
      (C : ℝ)*(harmonic C (2*t)/harmonic C t^2) := by
  have h := concentration_order_aux C hC s (t-s) (Or.inl ⟨hs, sub_nonneg.mpr hst⟩)
  rw [show s+(t-s) = t by ring] at h
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem feasibleHarmonicConcentration_anti (C : ℕ) (hC : 0 < C)
    {s t : ℝ} (ht : t ≤ 0) (hst : s ≤ t) :
    (C : ℝ)*(harmonic C (2*t)/harmonic C t^2) ≤
      (C : ℝ)*(harmonic C (2*s)/harmonic C s^2) := by
  have h := concentration_order_aux C hC t (s-t) (Or.inr ⟨ht, sub_nonpos.mpr hst⟩)
  rw [show t+(s-t) = s by ring] at h
  exact mul_le_mul_of_nonneg_left h (by positivity)

end
end NRRGProportionalCutoff
