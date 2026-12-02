module

public import NRRG.Cutoff.Proportional.Core
public import NRRG.Harmonic.PowerSums
public import NRRG.Cutoff.Proportional.Moments
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Conditional rank variance

Exact finite-population variance identities and uniform variance bounds for normalized
reciprocal-rank gain.

Part of NRRG Theory, Collection I.
-/

public section

open Filter
open scoped BigOperators Topology

namespace NRRGProportionalCutoff

noncomputable section
/-- Exact conditional variance of an additive rank score under uniform masks. -/
theorem maskMean_weighted_variance {K m : ℕ} (hm : m ≤ K) (w : Fin K → ℝ) :
    maskMean K m (fun R => (∑ r ∈ R, w r) ^ 2) -
        (((m : ℝ) / K) * ∑ r : Fin K, w r) ^ 2 =
      ((m : ℝ) / K - (m.choose 2 : ℝ) / (K.choose 2 : ℝ)) *
        (∑ r : Fin K, (w r) ^ 2) +
      ((m.choose 2 : ℝ) / (K.choose 2 : ℝ) - ((m : ℝ) / K) ^ 2) *
        (∑ r : Fin K, w r) ^ 2 := by
  classical
  let p : ℝ := (m : ℝ) / K
  let q : ℝ := (m.choose 2 : ℝ) / (K.choose 2 : ℝ)
  have hprob (r t : Fin K) :
      ((m.choose ({r,t} : Finset (Fin K)).card : ℝ) /
        (K.choose ({r,t} : Finset (Fin K)).card : ℝ)) =
        (if r = t then p - q else 0) + q := by
    by_cases h : r = t
    · subst t
      simp [p]
    · simp [h, q]
  rw [maskMean_weighted_square hm]
  have inner (r : Fin K) :
      (∑ t : Fin K, ((if r = t then p - q else 0) + q) * (w r * w t)) =
        (p-q)*(w r) ^ 2 + q*w r*(∑ t : Fin K, w t) := by
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.mul_sum, pow_two]
  simp only [hprob, inner, Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← pow_two]
  dsimp only [p,q]
  ring

private theorem cast_choose_two (n : ℕ) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    simp only [Nat.choose_one_right] at h
    have h' : ((n + 1 : ℕ) : ℝ) * (n : ℝ) =
        ((n + 1).choose 2 : ℝ) * 2 := by exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_one] at *
    nlinarith

/-- Finite population correction for conditional NRRG variance. -/
theorem maskMean_weighted_variance_closed {K m : ℕ}
    (hk : 1 < K) (hm : m ≤ K) (w : Fin K → ℝ) :
    maskMean K m (fun R => (∑ r ∈ R, w r) ^ 2) -
        (((m : ℝ) / K) * ∑ r : Fin K, w r) ^ 2 =
      ((m : ℝ) / K) * (1 - (m : ℝ) / K) * ((K : ℝ) / ((K : ℝ) - 1)) *
        ((∑ r : Fin K, (w r) ^ 2) - (∑ r : Fin K, w r) ^ 2 / K) := by
  rw [maskMean_weighted_variance hm, cast_choose_two, cast_choose_two]
  have hk' : (1 : ℝ) < K := by exact_mod_cast hk
  have hk₀ : (K : ℝ) ≠ 0 := by linarith
  have hk₁ : (K : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hk₀, hk₁]
  ring

/-- Above one, rank zero (the first rank) retains positive normalized mass. -/
theorem first_weight_uniform_lower {C K : ℕ} (hC : 0 < C) (hK : 0 < K)
    {a s : ℝ} (ha : 1 < a) (has : a ≤ s) :
    1 / realZeta a ≤ normalizedWeight C K s ⟨0,hK⟩ := by
  have hN : 0 < min C K := lt_min hC hK
  have hpos : 0 < harmonic (min C K) s := by
    unfold harmonic
    exact Finset.sum_pos (fun r _ => Real.rpow_pos_of_pos (by
      unfold rank
      positivity) _) ⟨⟨0,hN⟩, Finset.mem_univ _⟩
  have hbound : harmonic (min C K) s ≤ realZeta a := by
    unfold harmonic rank
    rw [← powerSum_eq_rank_sum]
    exact powerSum_uniform_upper _ ha has
  simpa [normalizedWeight, rank] using one_div_le_one_div_of_le hpos hbound

/-- Exact variance of NRRG conditional on a uniformly chosen size-m mask. -/
theorem conditional_nrrg_variance {C K m : ℕ}
    (hk : 1 < K) (hm : m ≤ K) (s : ℝ) :
    maskMean K m (fun R => (nrrg C s R) ^ 2) -
        (maskMean K m (nrrg C s)) ^ 2 =
      ((m : ℝ) / K) * (1 - (m : ℝ) / K) * ((K : ℝ) / ((K : ℝ) - 1)) *
        ((∑ r : Fin K, (normalizedWeight C K s r) ^ 2) -
          (∑ r : Fin K, normalizedWeight C K s r) ^ 2 / K) := by
  simp only [nrrg_eq_sum_normalizedWeight]
  rw [show nrrg C s = _ from funext (nrrg_eq_sum_normalizedWeight (K := K) C s)]
  rw [maskMean_weighted hm]
  exact maskMean_weighted_variance_closed hk hm (normalizedWeight C K s)

theorem normalized_squared_mass_uniform_lower {C K : ℕ} (hC : 0 < C) (hK : 0 < K)
    {a s : ℝ} (ha : 1 < a) (has : a ≤ s) :
    (1 / realZeta a) ^ 2 ≤ ∑ r : Fin K, (normalizedWeight C K s r) ^ 2 := by
  calc
    _ ≤ (normalizedWeight C K s ⟨0,hK⟩) ^ 2 :=
      pow_le_pow_left₀ (one_div_nonneg.mpr (realZeta_pos ha).le)
        (first_weight_uniform_lower hC hK ha has) 2
    _ ≤ _ := Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ (⟨0,hK⟩ : Fin K))

/-- The size-m NRRG variance stays positive whenever the hit fraction stays
inside (0,1) and the squared total weight divided by K is sufficiently small. -/
theorem conditional_nrrg_variance_uniform_lower {C K m : ℕ}
    (hC : 0 < C) (hK : 1 < K) (hm : m ≤ K) {a s : ℝ}
    (ha : 1 < a) (has : a ≤ s)
    (hsmall : (∑ r : Fin K, normalizedWeight C K s r) ^ 2 / K ≤
      (1 / realZeta a) ^ 2 / 2) :
    ((m : ℝ) / K) * (1 - (m : ℝ) / K) * ((1 / realZeta a) ^ 2 / 2) ≤
      maskMean K m (fun R => (nrrg C s R) ^ 2) -
        (maskMean K m (nrrg C s)) ^ 2 := by
  rw [conditional_nrrg_variance hK hm]
  have hmass := normalized_squared_mass_uniform_lower hC (by omega : 0 < K) ha has
  have hdiff : (1 / realZeta a) ^ 2 / 2 ≤
      (∑ r : Fin K, (normalizedWeight C K s r) ^ 2) -
        (∑ r : Fin K, normalizedWeight C K s r) ^ 2 / K := by linarith
  have hk' : (1 : ℝ) < K := by exact_mod_cast hK
  have hk0 : (0 : ℝ) < K := by linarith
  have hp : (m : ℝ) / K ≤ 1 :=
    (div_le_iff₀ hk0).mpr (by simpa using (show (m : ℝ) ≤ K by exact_mod_cast hm))
  have hcoeff : 0 ≤ ((m : ℝ) / K) * (1 - (m : ℝ) / K) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hp)
  have hf : 1 ≤ (K : ℝ) / ((K : ℝ) - 1) :=
    (le_div_iff₀ (sub_pos.mpr hk')).mpr (by linarith)
  calc
    _ ≤ ((m : ℝ) / K) * (1 - (m : ℝ) / K) *
        ((∑ r : Fin K, (normalizedWeight C K s r) ^ 2) -
          (∑ r : Fin K, normalizedWeight C K s r) ^ 2 / K) :=
      mul_le_mul_of_nonneg_left hdiff hcoeff
    _ ≤ _ := by
      grw [← hf]
      · rw [mul_one]
      · exact (show 0 ≤ (1 / realZeta a) ^ 2 / 2 by positivity).trans hdiff

theorem normalizedWeight_sum_uniform_upper {C K : ℕ} (hC : 0 < C) (hK : 0 < K)
    {a s : ℝ} (ha : 1 < a) (has : a ≤ s) :
    (∑ r : Fin K, normalizedWeight C K s r) ≤ realZeta a := by
  have hN : 0 < min C K := lt_min hC hK
  have hnorm : 1 ≤ harmonic (min C K) s := by
    unfold harmonic
    calc
      1 = rank (⟨0,hN⟩ : Fin (min C K)) ^ (-s) := by simp [rank]
      _ ≤ _ := Finset.single_le_sum
        (fun r _ => Real.rpow_nonneg (by unfold rank; positivity) _)
        (Finset.mem_univ (⟨0,hN⟩ : Fin (min C K)))
  have hbound : harmonic K s ≤ realZeta a := by
    unfold harmonic rank
    rw [← powerSum_eq_rank_sum]
    exact powerSum_uniform_upper _ ha has
  unfold normalizedWeight
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  change harmonic K s * (harmonic (min C K) s)⁻¹ ≤ realZeta a
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (zero_lt_one.trans_le hnorm)).2
  exact hbound.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hnorm (realZeta_pos ha).le)

theorem conditional_nrrg_variance_above_one {C K m : ℕ}
    (hC : 0 < C) (hK : 1 < K) (hm : m ≤ K) {a s : ℝ}
    (ha : 1 < a) (has : a ≤ s) (hlarge : 2 * (realZeta a) ^ 4 ≤ (K : ℝ)) :
    ((m : ℝ) / K) * (1 - (m : ℝ) / K) * ((1 / realZeta a) ^ 2 / 2) ≤
      maskMean K m (fun R => (nrrg C s R) ^ 2) -
        (maskMean K m (nrrg C s)) ^ 2 := by
  have hk0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hz := realZeta_pos ha
  apply conditional_nrrg_variance_uniform_lower hC hK hm ha has
  calc
    _ ≤ (realZeta a) ^ 2 / (K : ℝ) := by
      apply div_le_div_of_nonneg_right _ hk0.le
      apply pow_le_pow_left₀ _ (normalizedWeight_sum_uniform_upper hC
        (by omega : 0 < K) ha has)
      unfold normalizedWeight harmonic rank
      positivity
    _ ≤ _ := by
      apply (div_le_iff₀ hk0).mpr
      have hc := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (1 / realZeta a) ^ 2 / 2 by positivity)
      have he : (2 * realZeta a ^ 4) * ((1 / realZeta a) ^ 2 / 2) = realZeta a ^ 2 := by
        field_simp [hz.ne']
      rw [he] at hc
      simpa only [mul_comm] using hc

private theorem cast_choose_two_variance (n : ℕ) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    simp only [Nat.choose_one_right] at h
    have h' : ((n + 1 : ℕ) : ℝ) * (n : ℝ) =
        ((n + 1).choose 2 : ℝ) * 2 := by exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_one] at *
    nlinarith

end
end NRRGProportionalCutoff
