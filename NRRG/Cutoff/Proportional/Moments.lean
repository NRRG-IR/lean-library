module

public import NRRG.Foundations.HitSet.Core
public import NRRG.Cutoff.Proportional.Core
public import NRRG.Cutoff.Proportional.Reduction.Risk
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
# Conditional rank moments

Exact mask expectations, containment moments, ordered-pair average precision, and finite
rank-error risk decompositions.

Part of NRRG Theory, Collection I.
-/

public section

open Filter
open scoped BigOperators Topology

namespace NRRGProportionalCutoff

noncomputable section
@[expose] def maskMean (K m : ℕ) (f : Finset (Fin K) → ℝ) :=
  (∑ R ∈ masks K m, f R) / (K.choose m : ℝ)

theorem maskMean_contains {K m : ℕ} (A : Finset (Fin K)) :
    maskMean K m (fun R => if A ⊆ R then 1 else 0) =
      if A.card ≤ m then ((K - A.card).choose (m - A.card) : ℝ) / (K.choose m : ℝ)
      else 0 := by
  classical
  unfold maskMean
  rw [← Finset.sum_filter]
  by_cases h : A.card ≤ m
  · have hc := Finset.card_filter_powersetCard_subset A Finset.univ m
      (Finset.subset_univ A) h
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, masks, hc, ite_eq_left h]
  · have he : ((masks K m).filter (fun R => A ⊆ R)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro R hR
      obtain ⟨hm, hsub⟩ := Finset.mem_filter.mp hR
      exact h ((Finset.card_le_card hsub).trans_eq (Finset.mem_powersetCard.mp hm).2)
    rw [he]
    simp [h]

theorem maskMean_sum {K m : ℕ} {ι : Type*} (I : Finset ι)
    (f : ι → Finset (Fin K) → ℝ) :
    maskMean K m (fun R => ∑ i ∈ I, f i R) =
      ∑ i ∈ I, maskMean K m (f i) := by
  unfold maskMean
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem maskMean_contains_choose {K m : ℕ} (hm : m ≤ K)
    (A : Finset (Fin K)) :
    maskMean K m (fun R => if A ⊆ R then 1 else 0) =
      (m.choose A.card : ℝ) / (K.choose A.card : ℝ) := by
  rw [maskMean_contains]
  by_cases h : A.card ≤ m
  · rw [ite_eq_left h]
    have hc := Nat.choose_mul (n := K) h
    have hK : (K.choose A.card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (h.trans hm)).ne'
    have hm' : (K.choose m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hm).ne'
    apply (div_eq_div_iff hm' hK).mpr
    exact_mod_cast (Nat.mul_comm _ _).trans (hc.symm.trans (Nat.mul_comm _ _))
  · rw [ite_eq_right h, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]
    simp

theorem maskMean_mul_const {K m : ℕ} (f : Finset (Fin K) → ℝ) (a : ℝ) :
    maskMean K m (fun R => f R * a) = maskMean K m f * a := by
  unfold maskMean
  rw [← Finset.sum_mul]
  ring

theorem maskMean_weighted {K m : ℕ} (hm : m ≤ K) (w : Fin K → ℝ) :
    maskMean K m (fun R => ∑ r ∈ R, w r) =
      ((m : ℝ) / K) * ∑ r : Fin K, w r := by
  classical
  have hsingle (r : Fin K) :
      maskMean K m (fun R => if r ∈ R then 1 else 0) = (m : ℝ) / K := by
    simpa [Finset.singleton_subset_iff] using
      maskMean_contains_choose hm ({r} : Finset (Fin K))
  have hrewrite (R : Finset (Fin K)) :
      (∑ r ∈ R, w r) = ∑ r : Fin K, (if r ∈ R then 1 else 0) * w r := by
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    simp
  conv_lhs => rw [show (fun R => ∑ r ∈ R, w r) =
      (fun R => ∑ r : Fin K, (if r ∈ R then 1 else 0) * w r) from funext hrewrite]
  simp only [maskMean_sum, maskMean_mul_const, hsingle, Finset.mul_sum]

/-- Expectation of any finite linear combination of containment indicators.
Products of hit indicators can be written as containment of their union. -/
theorem maskMean_polynomial {K m : ℕ} (hm : m ≤ K) {ι : Type*}
    (I : Finset ι) (A : ι → Finset (Fin K)) (w : ι → ℝ) :
    maskMean K m (fun R => ∑ i ∈ I, (if A i ⊆ R then 1 else 0) * w i) =
      ∑ i ∈ I, ((m.choose (A i).card : ℝ) / (K.choose (A i).card : ℝ)) * w i := by
  simp only [maskMean_sum, maskMean_mul_const, maskMean_contains_choose hm]

theorem maskMean_weighted_square {K m : ℕ} (hm : m ≤ K) (w : Fin K → ℝ) :
    maskMean K m (fun R => (∑ r ∈ R, w r) ^ 2) =
      ∑ r : Fin K, ∑ t : Fin K,
        ((m.choose ({r,t} : Finset (Fin K)).card : ℝ) /
          (K.choose ({r,t} : Finset (Fin K)).card : ℝ)) * (w r * w t) := by
  classical
  have hrewrite (R : Finset (Fin K)) :
      (∑ r ∈ R, w r) = ∑ r : Fin K, (if ({r} : Finset _) ⊆ R then 1 else 0) * w r := by
    simp only [Finset.singleton_subset_iff, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    simp
  have hs (R : Finset (Fin K)) :
      (∑ r ∈ R, w r) ^ 2 = ∑ r : Fin K, ∑ t : Fin K,
        (if ({r,t} : Finset _) ⊆ R then 1 else 0) * (w r * w t) := by
    rw [hrewrite R, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_mul_mul_comm, containment_mul]
    simp only [Finset.singleton_union]
    by_cases hh : ({r,t} : Finset (Fin K)) ⊆ R <;> simp only [hh, ite_true, ite_false]
  conv_lhs => rw [show (fun R => (∑ r ∈ R, w r) ^ 2) = _ from funext hs]
  simp only [maskMean_sum, maskMean_mul_const, maskMean_contains_choose hm]

/-- The second moment of a finite sum of weighted hit-set indicators. -/
theorem maskMean_polynomial_square {K m : ℕ} (hm : m ≤ K) {ι : Type*}
    (I : Finset ι) (A : ι → Finset (Fin K)) (w : ι → ℝ) :
    maskMean K m
      (fun R => (∑ i ∈ I, (if A i ⊆ R then 1 else 0) * w i) ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I,
        ((m.choose (A i ∪ A j).card : ℝ) / (K.choose (A i ∪ A j).card : ℝ)) *
          (w i * w j) := by
  classical
  have hs (R : Finset (Fin K)) :
      (∑ i ∈ I, (if A i ⊆ R then 1 else 0) * w i) ^ 2 =
        ∑ i ∈ I, ∑ j ∈ I, (if A i ∪ A j ⊆ R then 1 else 0) * (w i * w j) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_mul_mul_comm, containment_mul]
  conv_lhs => rw [show (fun R => (∑ i ∈ I, (if A i ⊆ R then 1 else 0) * w i) ^ 2) =
      _ from funext hs]
  simp only [maskMean_sum, maskMean_mul_const, maskMean_contains_choose hm]

/-- Average precision written as a sum over ordered pairs of hit ranks. -/
@[expose] def orderedPairAP {K : ℕ} (C : ℕ) (R : Finset (Fin K)) : ℝ :=
  ∑ r : Fin K, ∑ t : Fin K,
    (if ({r,t} : Finset (Fin K)) ⊆ R then 1 else 0) *
      (if t ≤ r then 1 / ((C : ℝ) * ((r.val : ℝ) + 1)) else 0)

theorem maskMean_orderedPairAP {K m : ℕ} (hm : m ≤ K) (C : ℕ) :
    maskMean K m (orderedPairAP C) =
      ∑ r : Fin K, ∑ t : Fin K,
        ((m.choose ({r,t} : Finset (Fin K)).card : ℝ) /
          (K.choose ({r,t} : Finset (Fin K)).card : ℝ)) *
          (if t ≤ r then 1 / ((C : ℝ) * ((r.val : ℝ) + 1)) else 0) := by
  unfold orderedPairAP
  simp only [maskMean_sum, maskMean_mul_const, maskMean_contains_choose hm]

theorem orderedPairAP_eq_filtered {K : ℕ} (C : ℕ) (R : Finset (Fin K)) :
    orderedPairAP C R =
      (∑ r ∈ R, ((R.filter (fun t => t ≤ r)).card : ℝ) / ((r.val : ℝ) + 1)) / C := by
  classical
  unfold orderedPairAP
  rw [div_eq_mul_inv, Finset.sum_mul]
  have inner (r : Fin K) :
      (∑ t : Fin K, (if ({r,t} : Finset (Fin K)) ⊆ R then (1 : ℝ) else 0) *
        (if t ≤ r then 1 / ((C : ℝ) * ((r.val : ℝ) + 1)) else 0)) =
      if r ∈ R then ((R.filter (fun t => t ≤ r)).card : ℝ) /
        ((r.val : ℝ) + 1) * (C : ℝ)⁻¹ else 0 := by
    by_cases hr : r ∈ R
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, hr, true_and,
        ite_true, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.sum_const, nsmul_eq_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · simp [Finset.insert_subset_iff, hr]
  simp only [inner, ← Finset.sum_filter]
  simp

@[expose] def rankErrorWeight {K : ℕ} (C : ℕ) (w : Fin K → ℝ) (p : Fin K × Fin K) :=
  (if p.1 = p.2 then w p.1 else 0) -
    (if p.2 ≤ p.1 then 1 / ((C : ℝ) * ((p.1.val : ℝ) + 1)) else 0)

theorem maskMean_scoreError_square {K m : ℕ} (hm : m ≤ K)
    (C : ℕ) (w : Fin K → ℝ) :
    maskMean K m (fun R => ((∑ r ∈ R, w r) - orderedPairAP C R) ^ 2) =
      ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
        ((m.choose (({p.1,p.2} : Finset (Fin K)) ∪ {q.1,q.2}).card : ℝ) /
          (K.choose (({p.1,p.2} : Finset (Fin K)) ∪ {q.1,q.2}).card : ℝ)) *
          (rankErrorWeight C w p * rankErrorWeight C w q) := by
  classical
  have h (R : Finset (Fin K)) :
      (∑ r ∈ R, w r) - orderedPairAP C R =
        ∑ p : Fin K × Fin K, (if ({p.1,p.2} : Finset (Fin K)) ⊆ R then 1 else 0) *
          rankErrorWeight C w p := by
    unfold rankErrorWeight orderedPairAP
    simp only [Fintype.sum_prod_type, mul_sub, Finset.sum_sub_distrib]
    congr 1
    have inner (r : Fin K) :
        (∑ t : Fin K, (if ({r,t} : Finset (Fin K)) ⊆ R then (1 : ℝ) else 0) *
          (if r = t then w r else 0)) = if r ∈ R then w r else 0 := by
      simp [mul_ite, Finset.singleton_subset_iff]
    simp only [inner, ← Finset.sum_filter]
    simp
  rw [show (fun R => ((∑ r ∈ R, w r) - orderedPairAP C R) ^ 2) = _ from
    funext (fun R => congrArg (fun x : ℝ => x^2) (h R))]
  exact maskMean_polynomial_square hm Finset.univ
    (fun p : Fin K × Fin K => ({p.1,p.2} : Finset (Fin K))) (rankErrorWeight C w)

/-- Exact finite risk as a sum over pairs of rank pairs. This eliminates
the exponential sum over relevance masks. -/
theorem finiteMSE_rank_moments {C K : ℕ} (hCK : C ≤ K) (s : ℝ) :
    finiteMSE C K s =
      (∑ m : Fin (C + 1), ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
        ((m.val.choose (({p.1,p.2} : Finset (Fin K)) ∪ {q.1,q.2}).card : ℝ) /
          (K.choose (({p.1,p.2} : Finset (Fin K)) ∪ {q.1,q.2}).card : ℝ)) *
          (rankErrorWeight C (normalizedWeight C K s) p *
            rankErrorWeight C (normalizedWeight C K s) q)) /
        ((C : ℝ) + 1) := by
  unfold finiteMSE
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  have hm : m.val ≤ K := (Nat.lt_succ_iff.mp m.isLt).trans hCK
  change maskMean K m.val (fun R => (nrrg C s R - ap C R) ^ 2) = _
  simp only [nrrg_eq_sum_normalizedWeight]
  have hap (R : Finset (Fin K)) : ap C R = orderedPairAP C R :=
    (orderedPairAP_eq_filtered C R).symm
  simp only [hap]
  exact maskMean_scoreError_square hm C (normalizedWeight C K s)

end
end NRRGProportionalCutoff
