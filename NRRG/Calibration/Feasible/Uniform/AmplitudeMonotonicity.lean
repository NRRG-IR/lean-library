import NRRG.Calibration.Feasible.Risk.GlobalOptimality

/-! Collection I — Phase II.6B: finite amplitude order and concentration. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

private theorem amplitude_pair_lt {x y s t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x < y) (hst : s < t) :
    x ^ (-s) * y ^ (-t) < x ^ (-t) * y ^ (-s) := by
  have hp := Real.rpow_lt_rpow hx.le hxy (sub_pos.mpr hst)
  conv in x ^ (-s) => rw [show -s = -t + (t - s) by ring, Real.rpow_add hx]
  conv in y ^ (-s) => rw [show -s = -t + (t - s) by ring, Real.rpow_add hy]
  calc
    _ = (x ^ (-t) * y ^ (-t)) * x ^ (t - s) := by ring
    _ < (x ^ (-t) * y ^ (-t)) * y ^ (t - s) :=
      mul_lt_mul_of_pos_left hp (by positivity)
    _ = _ := by ring

private theorem amplitude_sum_lt {K D : ℕ} (hK : 0 < K) (hD : 0 < D)
    {s t : ℝ} (hst : s < t) :
    (∑ i ∈ Finset.range K, ((i : ℝ) + 1) ^ (-s)) *
      (∑ j ∈ Finset.range D, (((K + j : ℕ) : ℝ) + 1) ^ (-t)) <
    (∑ i ∈ Finset.range K, ((i : ℝ) + 1) ^ (-t)) *
      (∑ j ∈ Finset.range D, (((K + j : ℕ) : ℝ) + 1) ^ (-s)) := by
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  have hp (i : ℕ) (hi : i ∈ Finset.range K) (j : ℕ) :
      ((i : ℝ) + 1) ^ (-s) * (((K + j : ℕ) : ℝ) + 1) ^ (-t) <
      ((i : ℝ) + 1) ^ (-t) * (((K + j : ℕ) : ℝ) + 1) ^ (-s) := by
    apply amplitude_pair_lt (by positivity) (by positivity) _ hst
    have hij : i < K + j := by have := Finset.mem_range.mp hi; omega
    exact by
      have hcast : (i : ℝ) < ((K + j : ℕ) : ℝ) := by exact_mod_cast hij
      linarith only [hcast]
  have hi (i : ℕ) (h : i ∈ Finset.range K) :
      (∑ j ∈ Finset.range D, ((i : ℝ) + 1) ^ (-s) *
        (((K + j : ℕ) : ℝ) + 1) ^ (-t)) <
      ∑ j ∈ Finset.range D, ((i : ℝ) + 1) ^ (-t) *
        (((K + j : ℕ) : ℝ) + 1) ^ (-s) := by
    apply Finset.sum_lt_sum
    · exact fun j _ => (hp i h j).le
    · exact ⟨0, Finset.mem_range.mpr hD, hp i h 0⟩
  apply Finset.sum_lt_sum
  · exact fun i h => (hi i h).le
  · exact ⟨0, Finset.mem_range.mpr hK, hi 0 (Finset.mem_range.mpr hK)⟩

/-- The full-capacity amplitude is strictly increasing in degree below capacity. -/
theorem feasibleFullTotal_strictMono {C K : ℕ} (hK : 0 < K) (hKC : K < C) :
    StrictMono (feasibleFullTotal C K) := by
  intro s t hst
  simp only [feasibleFullTotal_eq, harmonic_eq_powerSum]
  apply (div_lt_div_iff₀ (powerSum_pos (lt_trans hK hKC) s)
    (powerSum_pos (lt_trans hK hKC) t)).mpr
  let tail (u : ℝ) := ∑ j ∈ Finset.range (C - K),
    (((K + j : ℕ) : ℝ) + 1) ^ (-u)
  have hs (u : ℝ) : powerSum C u = powerSum K u + tail u := by
    conv_lhs => rw [← Nat.add_sub_of_le hKC.le]
    exact Finset.sum_range_add (fun i : ℕ => ((i : ℝ) + 1) ^ (-u)) K (C - K)
  have hcross : powerSum K s * tail t < powerSum K t * tail s := by
    exact amplitude_sum_lt hK (Nat.sub_pos_of_lt hKC) hst
  rw [hs s, hs t]
  calc
    powerSum K s * (powerSum K t + tail t) =
        powerSum K s * powerSum K t + powerSum K s * tail t := by ring
    _ < powerSum K s * powerSum K t + powerSum K t * tail s :=
      by linarith only [hcross]
    _ = powerSum K t * (powerSum K s + tail s) := by ring

/-- Nonnegativity of the finite population concentration correction. -/
theorem feasibleFullCorrection_nonneg {C K : ℕ} (hk : 1 < K) (s : ℝ) :
    0 ≤ feasibleFullCorrection C K s := by
  let w := feasibleScoreWeight (K := K) C s
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K)) w (fun _ => 1)
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  have hk' : (1 : ℝ) < K := by exact_mod_cast hk
  have h' := (div_le_iff₀ (show 0 < (K : ℝ) by linarith)).mpr h
  unfold feasibleFullCorrection feasibleFullSquareMass feasibleFullTotal
  exact mul_nonneg (by positivity) (sub_nonneg.mpr h')

/-- Amplitude consistency implies canonical degree consistency without an
external monotonicity assumption. -/
theorem feasibleMovingDegree_tendsto_of_amplitude_unconditional
    {K : ℕ → ℕ} {s : ℕ → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (ha : Tendsto (fun C => feasibleFullTotal C (K C) (s C)) atTop (𝓝 (3 * κ / 4))) :
    Tendsto s atTop (𝓝 (feasibleCanonicalDegree κ)) := by
  have hK := (feasible_cutoff_ratios hκ hr).2.2.1
  apply feasibleMovingDegree_tendsto_of_amplitude hκ hκ1 hr _ ha
  filter_upwards [hr.eventually (gt_mem_nhds hκ1), eventually_ge_atTop (1 : ℕ),
    hK.eventually (eventually_ge_atTop (1 : ℕ))] with C hc hp hk
  have hp' : (0 : ℝ) < C := by exact_mod_cast hp
  have hh : (K C : ℝ) < C := by
    simpa only [one_mul] using (div_lt_iff₀ hp').mp hc
  exact (feasibleFullTotal_strictMono (by omega : 0 < K C)
    (by exact_mod_cast hh : K C < C)).monotone

end
end NRRGProportionalCutoff
