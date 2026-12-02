module

public import Mathlib
public import NRRG.Foundations.Chain.NRRGChainCore

/-!
# NRRG Chain: Hit-Order Weighting

The historical development of hit-order weighting and its relationships with
Average Precision and normalized reciprocal-rank gain.

This module preserves an independent historical development of NRRG Theory.
Shared foundational declarations are imported from `NRRGChainCore`.
-/

public section

open Filter
open scoped BigOperators Topology

namespace NRRGChain.HitOrderWeighting

noncomputable section

private def weightedRR {m : ℕ} (r : Fin m → ℕ) (b : ℝ) : ℝ :=
  (∑ i : Fin m, powerLawWeight (hitOrder i) b * reciprocalRank r i) /
  (∑ i : Fin m, powerLawWeight (hitOrder i) b)

-- Original A(1,b), with weights j^(1-b).
@[expose] def A {m : ℕ} (r : Fin m → ℕ) (b : ℝ) : ℝ :=
  (∑ i : Fin m,
    NRRGChain.powerLawWeight
      (NRRGChain.hitOrder i) (b - 1) *
      NRRGChain.reciprocalRank r i) /
  (∑ i : Fin m,
    NRRGChain.powerLawWeight
      (NRRGChain.hitOrder i) (b - 1))

lemma A_original_formula {m : ℕ} (r : Fin m → ℕ) (b : ℝ) :
    A r b =
      (∑ i : Fin m,
        Real.exp ((1 - b) * Real.log (hitOrder i)) * reciprocalRank r i) /
      (∑ i : Fin m, Real.exp ((1 - b) * Real.log (hitOrder i))) := by
  simp only [A, powerLawWeight, neg_sub]

-- For positive ranks, S(s,b) is Σ j^(1-b) / r_j^s.
@[expose] def S {m : ℕ} (r : Fin m → ℕ) (s b : ℝ) : ℝ :=
  ∑ i : Fin m, Real.exp
    ((1 - b) * Real.log (hitOrder i) - s * Real.log (r i : ℝ))

@[expose] def nrrgZero (m D : ℕ) : ℝ :=
  (m : ℝ) / D

-- AP@K uses the full Query Capacity C as denominator.
@[expose] def recallAt (m C : ℕ) : ℝ :=
  (m : ℝ) / C

@[expose] def precisionAt (m K : ℕ) : ℝ :=
  (m : ℝ) / K

lemma finite_sum_limit {ι X : Type*} (t : Finset ι) (l : Filter X)
    (f : ι → X → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ t, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x => ∑ i ∈ t, f i x) l (𝓝 (∑ i ∈ t, g i)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using (tendsto_const_nhds (x := (0 : ℝ)))
  | @insert i t hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i t)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma S_one {m : ℕ} (r : Fin m → ℕ)
    (hr : ∀ i, 0 < r i) (b : ℝ) :
    S r 1 b = ∑ i : Fin m, powerLawWeight (hitOrder i) b * precisionAtHit r i := by
  unfold S
  apply Finset.sum_congr rfl
  intro i _
  have hri : 0 < (r i : ℝ) := by exact_mod_cast hr i
  rw [show (1 - b) * Real.log (hitOrder i) -
      1 * Real.log (r i : ℝ) =
      -b * Real.log (hitOrder i) +
        (Real.log (hitOrder i) - Real.log (r i : ℝ)) by ring]
  rw [Real.exp_add, Real.exp_sub, Real.exp_log (hitOrder_pos i),
      Real.exp_log hri]
  rfl

lemma S_one_one {m : ℕ} (r : Fin m → ℕ)
    (hr : ∀ i, 0 < r i) :
    S r 1 1 = ∑ i : Fin m, reciprocalRank r i := by
  unfold S
  apply Finset.sum_congr rfl
  intro i _
  have hri : 0 < (r i : ℝ) := by exact_mod_cast hr i
  simp [reciprocalRank, Real.exp_neg, Real.exp_log hri, one_div]

lemma S_balance_exp {m : ℕ} (r : Fin m → ℕ)
    (hr : ∀ i, 0 < r i) (s : ℝ) :
    S r s (1 - s) =
      ∑ i : Fin m, Real.exp (s * Real.log (precisionAtHit r i)) := by
  unfold S
  apply Finset.sum_congr rfl
  intro i _
  have hri : 0 < (r i : ℝ) := by exact_mod_cast hr i
  unfold precisionAtHit
  rw [Real.log_div (ne_of_gt (hitOrder_pos i)) (ne_of_gt hri)]
  congr 1
  ring

lemma S_balance {m : ℕ} (r : Fin m → ℕ)
    (hr : ∀ i, 0 < r i) (s : ℝ) :
    S r s (1 - s) = ∑ i : Fin m, precisionAtHit r i ^ s := by
  rw [S_balance_exp r hr]
  apply Finset.sum_congr rfl
  intro i _
  have hri : 0 < (r i : ℝ) := by exact_mod_cast hr i
  have hp : 0 < precisionAtHit r i := div_pos (hitOrder_pos i) hri
  simp only [Real.rpow_def_of_pos hp, mul_comm s (Real.log (precisionAtHit r i))]

lemma S_balance_limit {m : ℕ} (r : Fin m → ℕ)
    (hr : ∀ i, 0 < r i) :
    Tendsto (fun a : ℝ => S r (1 / a) (1 - 1 / a)) atTop
      (𝓝 (m : ℝ)) := by
  have hinv : Tendsto (fun a : ℝ => 1 / a) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_inv_atTop_zero :
        Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0))
  have h := finite_sum_limit Finset.univ atTop
    (fun (i : Fin m) (a : ℝ) =>
      Real.exp ((1 / a) * Real.log (precisionAtHit r i)))
    (fun _ => (1 : ℝ)) (by
      intro i _
      have ht := hinv.mul_const (Real.log (precisionAtHit r i))
      have hexp : Tendsto Real.exp (𝓝 (0 : ℝ)) (𝓝 (Real.exp 0)) :=
        Real.continuous_exp.continuousAt.tendsto
      rw [zero_mul] at ht
      simpa only [Function.comp_def, Real.exp_zero] using hexp.comp ht)
  simpa only [S_balance_exp r hr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using h

-- Divide every weight by the weight at e before taking a limit.
private lemma weightedRR_rescale {m : ℕ}
    (r : Fin m → ℕ) (e : Fin m) (b : ℝ) :
    weightedRR r b =
      (∑ i : Fin m,
        Real.exp (-b * (Real.log (hitOrder i) - Real.log (hitOrder e))) *
          reciprocalRank r i) /
      (∑ i : Fin m,
        Real.exp (-b * (Real.log (hitOrder i) - Real.log (hitOrder e)))) := by
  let v (i : Fin m) :=
    Real.exp (-b * (Real.log (hitOrder i) - Real.log (hitOrder e)))
  have hw (i : Fin m) :
      powerLawWeight (hitOrder i) b = powerLawWeight (hitOrder e) b * v i := by
    unfold powerLawWeight v
    rw [← Real.exp_add]
    congr 1
    ring
  have hn :
      (∑ i : Fin m, powerLawWeight (hitOrder i) b * reciprocalRank r i) =
        powerLawWeight (hitOrder e) b * ∑ i : Fin m, v i * reciprocalRank r i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (congrArg (fun x => x * reciprocalRank r i) (hw i)).trans (mul_assoc _ _ _)
  have hd :
      (∑ i : Fin m, powerLawWeight (hitOrder i) b) =
        powerLawWeight (hitOrder e) b * ∑ i : Fin m, v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hw i)
  unfold weightedRR
  rw [hn, hd]
  change (powerLawWeight (hitOrder e) b * ∑ i, v i * reciprocalRank r i) /
    (powerLawWeight (hitOrder e) b * ∑ i, v i) =
      (∑ i, v i * reciprocalRank r i) / (∑ i, v i)
  have hne : powerLawWeight (hitOrder e) b ≠ 0 := ne_of_gt (Real.exp_pos _)
  exact mul_div_mul_left _ _ hne

private lemma weightedRR_limit_of_rescaled_weights {m : ℕ}
    (r : Fin m → ℕ) (e : Fin m) (l : Filter ℝ)
    (hw : ∀ i : Fin m, Tendsto
      (fun b : ℝ =>
        Real.exp (-b * (Real.log (hitOrder i) - Real.log (hitOrder e))))
      l (𝓝 (if i = e then 1 else 0))) :
    Tendsto (weightedRR r) l (𝓝 (reciprocalRank r e)) := by
  classical
  let v (i : Fin m) (b : ℝ) :=
    Real.exp (-b * (Real.log (hitOrder i) - Real.log (hitOrder e)))
  have hn := finite_sum_limit Finset.univ l
    (fun i b => v i b * reciprocalRank r i)
    (fun i => (if i = e then (1 : ℝ) else 0) * reciprocalRank r i)
    (fun i _ => (hw i).mul_const (reciprocalRank r i))
  have hd := finite_sum_limit Finset.univ l v
    (fun i => if i = e then (1 : ℝ) else 0) (fun i _ => hw i)
  have hn' : Tendsto (fun b => ∑ i, v i b * reciprocalRank r i) l
      (𝓝 (reciprocalRank r e)) := by
    simpa [ite_mul] using hn
  have hd' : Tendsto (fun b => ∑ i, v i b) l (𝓝 (1 : ℝ)) := by
    simpa using hd
  have heq :
      weightedRR r = fun b => (∑ i, v i b * reciprocalRank r i) / (∑ i, v i b) := by
    funext b
    exact weightedRR_rescale r e b
  rw [heq]
  have hquot := hn'.div hd' one_ne_zero
  change Tendsto
    (fun b => (∑ i, v i b * reciprocalRank r i) / (∑ i, v i b))
    l (𝓝 (reciprocalRank r e / (1 : ℝ))) at hquot
  simpa only [div_one] using hquot

private lemma weightedRR_atTop {m : ℕ} (r : Fin m → ℕ) (e : Fin m)
    (he : ∀ i, i ≠ e → hitOrder e < hitOrder i) :
    Tendsto (weightedRR r) atTop (𝓝 (reciprocalRank r e)) := by
  apply weightedRR_limit_of_rescaled_weights r e atTop
  intro i
  by_cases hi : i = e
  · subst i
    simp
  · have hd : 0 < Real.log (hitOrder i) - Real.log (hitOrder e) :=
      sub_pos.mpr
        (Real.strictMonoOn_log (hitOrder_pos e) (hitOrder_pos i) (he i hi))
    have ht : Tendsto
        (fun b : ℝ => -b * (Real.log (hitOrder i) - Real.log (hitOrder e)))
        atTop atBot := by
      simpa only [Function.comp_def, id_eq, neg_mul] using
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hd)
    have htarget : (if i = e then (1 : ℝ) else 0) = 0 := by simp [hi]
    rw [htarget]
    simpa only [Function.comp_def] using Real.tendsto_exp_atBot.comp ht

private lemma weightedRR_atBot {m : ℕ} (r : Fin m → ℕ) (e : Fin m)
    (he : ∀ i, i ≠ e → hitOrder i < hitOrder e) :
    Tendsto (weightedRR r) atBot (𝓝 (reciprocalRank r e)) := by
  apply weightedRR_limit_of_rescaled_weights r e atBot
  intro i
  by_cases hi : i = e
  · subst i
    simp
  · have hd : 0 < Real.log (hitOrder e) - Real.log (hitOrder i) :=
      sub_pos.mpr
        (Real.strictMonoOn_log (hitOrder_pos i) (hitOrder_pos e) (he i hi))
    have heq (b : ℝ) :
        -b * (Real.log (hitOrder i) - Real.log (hitOrder e)) =
          b * (Real.log (hitOrder e) - Real.log (hitOrder i)) := by ring
    have htarget : (if i = e then (1 : ℝ) else 0) = 0 := by simp [hi]
    rw [htarget]
    simpa only [heq, Function.comp_def, id_eq] using
      Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hd)

lemma A_atTop {m : ℕ} (r : Fin m → ℕ) (e : Fin m)
    (he : ∀ i, i ≠ e → hitOrder e < hitOrder i) :
    Tendsto (A r) atTop (𝓝 (reciprocalRank r e)) := by
  have hshift : Tendsto (fun b : ℝ => b - 1) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro x
    filter_upwards [eventually_ge_atTop (x + 1)] with b hb
    linarith only [hb]
  change Tendsto (fun b : ℝ => weightedRR r (b - 1)) atTop (𝓝 (reciprocalRank r e))
  exact (weightedRR_atTop r e he).comp hshift

lemma A_atBot {m : ℕ} (r : Fin m → ℕ) (e : Fin m)
    (he : ∀ i, i ≠ e → hitOrder i < hitOrder e) :
    Tendsto (A r) atBot (𝓝 (reciprocalRank r e)) := by
  have hshift : Tendsto (fun b : ℝ => b - 1) atBot atBot := by
    refine tendsto_atBot.2 ?_
    intro x
    filter_upwards [eventually_le_atBot (x + 1)] with b hb
    linarith only [hb]
  change Tendsto (fun b : ℝ => weightedRR r (b - 1)) atBot (𝓝 (reciprocalRank r e))
  exact (weightedRR_atBot r e he).comp hshift

set_option maxHeartbeats 1500000 in
-- Allow extra heartbeats for the full chain of inequalities and limits.
theorem unified_chain {m C K : ℕ} (r : Fin m → ℕ)
    (hm : 0 < m) (hmC : m ≤ C) (hmK : m ≤ K)
    (hmono : StrictMono r)
    (hfit : ∀ i, i.val + 1 ≤ r i)
    (_hcutoff : ∀ i, r i ≤ K)
    (β α : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hα : 1 ≤ α) :
    let D := min C K
    let first : Fin m := ⟨0, hm⟩
    let last : Fin m := ⟨m - 1, by omega⟩
    Tendsto (A r) atBot (𝓝 (reciprocalRank r last)) ∧
    reciprocalRank r last ≤ A r β ∧
    A r β ≤ reciprocalRank r first ∧
    Tendsto (A r) atTop (𝓝 (reciprocalRank r first)) ∧
    reciprocalRank r first ≤ S r 1 1 ∧
    S r 1 1 = (∑ i : Fin m, reciprocalRank r i) ∧
    (∑ i : Fin m, reciprocalRank r i) =
      idealReciprocalRankGain D * degreeOneNormalizedRankGain r D ∧
    S r 1 1 ≤ S r 1 β ∧
    S r 1 β = (∑ i : Fin m, powerLawWeight (hitOrder i) β * precisionAtHit r i) ∧
    S r 1 β ≤ S r 1 0 ∧
    S r 1 0 = (C : ℝ) * averagePrecisionAt r C ∧
    S r 1 0 ≤ S r (1 / α) (1 - 1 / α) ∧
    S r (1 / α) (1 - 1 / α) =
      (∑ i : Fin m, precisionAtHit r i ^ (1 / α : ℝ)) ∧
    S r (1 / α) (1 - 1 / α) ≤ S r 0 1 ∧
    Tendsto (fun a : ℝ => S r (1 / a) (1 - 1 / a)) atTop
      (𝓝 (S r 0 1)) ∧
    S r 0 1 = (D : ℝ) * nrrgZero m D ∧
    (D : ℝ) * nrrgZero m D = (C : ℝ) * recallAt m C ∧
    (C : ℝ) * recallAt m C = (K : ℝ) * precisionAt m K ∧
    (K : ℝ) * precisionAt m K = (m : ℝ) := by
  dsimp only
  let first : Fin m := ⟨0, hm⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  have hr (i : Fin m) : 0 < r i := by
    have hi := hfit i
    omega
  have hrR (i : Fin m) : 0 < (r i : ℝ) := by
    exact_mod_cast hr i
  have hfirst (i : Fin m) : first ≤ i := by
    change 0 ≤ i.val
    exact Nat.zero_le _
  have hlast (i : Fin m) : i ≤ last := by
    change i.val ≤ m - 1
    have hi := i.isLt
    omega
  have horder {i j : Fin m} (hij : i < j) : hitOrder i < hitOrder j := by
    change i.val < j.val at hij
    have hcast : (i.val : ℝ) < (j.val : ℝ) := by
      exact_mod_cast hij
    unfold hitOrder
    linarith only [hcast]
  have hrr {i j : Fin m} (hij : i ≤ j) : reciprocalRank r j ≤ reciprocalRank r i := by
    unfold reciprocalRank
    apply one_div_le_one_div_of_le (hrR i)
    exact_mod_cast hmono.monotone hij
  have hw (i : Fin m) : 0 < powerLawWeight (hitOrder i) (β - 1) :=
    Real.exp_pos _
  have hwSum : 0 < ∑ i : Fin m, powerLawWeight (hitOrder i) (β - 1) :=
    Finset.sum_pos (fun i _ => hw i) ⟨first, Finset.mem_univ _⟩
  have hAlo : reciprocalRank r last ≤ A r β := by
    unfold A
    apply (le_div_iff₀ hwSum).2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm (reciprocalRank r last) (powerLawWeight (hitOrder i) (β - 1))]
    exact mul_le_mul_of_nonneg_left (hrr (hlast i)) (hw i).le
  have hAhi : A r β ≤ reciprocalRank r first := by
    unfold A
    apply (div_le_iff₀ hwSum).2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm (reciprocalRank r first) (powerLawWeight (hitOrder i) (β - 1))]
    exact mul_le_mul_of_nonneg_left (hrr (hfirst i)) (hw i).le
  have hp (i : Fin m) : 0 < precisionAtHit r i :=
    div_pos (hitOrder_pos i) (hrR i)
  have hp₁ (i : Fin m) : precisionAtHit r i ≤ 1 := by
    unfold precisionAtHit hitOrder
    exact (div_le_one (hrR i)).2 (by exact_mod_cast hfit i)
  have hSmono {a b : ℝ} (hab : a ≤ b) : S r 1 b ≤ S r 1 a := by
    rw [S_one r hr b, S_one r hr a]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (hp i).le
    have ho : 1 ≤ hitOrder i := by
      unfold hitOrder
      have hi : 0 ≤ (i.val : ℝ) := by positivity
      linarith only [hi]
    unfold powerLawWeight
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hab) (Real.log_nonneg ho))
  have hC : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  have hK : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hDnat : 0 < min C K := lt_min (hm.trans_le hmC) (hm.trans_le hmK)
  have hD : ((min C K : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hDnat)
  have hH : idealReciprocalRankGain (min C K) ≠ 0 :=
    ne_of_gt (idealReciprocalRankGain_pos hDnat)
  have hAP : S r 1 0 = ∑ i : Fin m, precisionAtHit r i := by
    rw [S_one r hr]
    simp [powerLawWeight]
  have hEnd : S r 0 1 = (m : ℝ) := by simp [S]
  have hαpos : 0 < α := by linarith
  have hs₀ : 0 ≤ 1 / α := (one_div_pos.mpr hαpos).le
  have hs₁ : 1 / α ≤ 1 := (div_le_one hαpos).2 hα
  have hlimitLast := A_atBot r last (fun i hi =>
    horder (lt_of_le_of_ne (hlast i) hi))
  have hlimitFirst := A_atTop r first (fun i hi =>
    horder (lt_of_le_of_ne (hfirst i) (Ne.symm hi)))
  refine ⟨hlimitLast, hAlo, hAhi, hlimitFirst, ?_, S_one_one r hr, ?_,
    hSmono hβ₁, S_one r hr β, hSmono hβ₀, ?_, ?_,
    S_balance r hr _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [S_one_one r hr]
    exact Finset.single_le_sum
      (fun i _ => (one_div_pos.mpr (hrR i)).le) (Finset.mem_univ first)
  · exact (mul_div_cancel₀ _ hH).symm
  · rw [hAP]
    exact (mul_div_cancel₀ _ hC).symm
  · rw [hAP, S_balance r hr]
    apply Finset.sum_le_sum
    intro i _
    calc
      precisionAtHit r i = precisionAtHit r i ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ precisionAtHit r i ^ (1 / α : ℝ) := by
        rw [Real.rpow_def_of_pos (hp i), Real.rpow_def_of_pos (hp i)]
        apply Real.exp_le_exp.mpr
        have hl : Real.log (precisionAtHit r i) ≤ 0 :=
          Real.log_nonpos (hp i).le (hp₁ i)
        nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (neg_nonneg.mpr hl)]
  · rw [S_balance r hr, hEnd]
    calc
      (∑ i : Fin m, precisionAtHit r i ^ (1 / α : ℝ)) ≤
          ∑ _i : Fin m, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        simpa using Real.rpow_le_rpow (hp i).le (hp₁ i) hs₀
      _ = (m : ℝ) := by simp
  · rw [hEnd]
    exact S_balance_limit r hr
  · rw [hEnd]
    exact (mul_div_cancel₀ _ hD).symm
  · unfold nrrgZero recallAt
    rw [mul_div_cancel₀ _ hD, mul_div_cancel₀ _ hC]
  · unfold recallAt precisionAt
    rw [mul_div_cancel₀ _ hC, mul_div_cancel₀ _ hK]
  · unfold precisionAt
    exact mul_div_cancel₀ _ hK

-- H(n,t) = Σ j^(-t), indexed by the n available positions.
@[expose] def H (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, powerLawWeight (hitOrder i) t

lemma H_zero (n : ℕ) : H n 0 = (n : ℝ) := by
  simp [H, powerLawWeight]

lemma H_one (n : ℕ) : H n 1 = idealReciprocalRankGain n := by
  unfold H idealReciprocalRankGain
  apply Finset.sum_congr rfl
  intro i _
  unfold powerLawWeight
  rw [neg_one_mul, Real.exp_neg, Real.exp_log (hitOrder_pos i), one_div]

-- A r b in the first proof represents the s = 1 slice of A(s,b).
lemma A_eq_S_div_H {m : ℕ} (r : Fin m → ℕ)
    (hr : ∀ i, 0 < r i) (b : ℝ) :
    A r b = S r 1 b / H m (b - 1) := by
  unfold A H
  congr 1
  unfold S
  apply Finset.sum_congr rfl
  intro i _
  have hri : 0 < (r i : ℝ) := by exact_mod_cast hr i
  rw [one_mul, Real.exp_sub, Real.exp_log hri]
  simp only [powerLawWeight, neg_sub, reciprocalRank, div_eq_mul_inv, one_mul]

-- A singleton is normalized by H(1,1) = 1.
@[expose] def nrrgSingleton {m : ℕ} (r : Fin m → ℕ) (i : Fin m) : ℝ :=
  reciprocalRank r i / H 1 1

lemma nrrgSingleton_eq_rr {m : ℕ} (r : Fin m → ℕ) (i : Fin m) :
    nrrgSingleton r i = reciprocalRank r i := by
  have h : H 1 1 = 1 := by
    rw [H_one]
    simp [idealReciprocalRankGain, hitOrder]
  simp [nrrgSingleton, h]

lemma hitOrder_mul_nrrgSingleton {m : ℕ} (r : Fin m → ℕ) (i : Fin m) :
    hitOrder i * nrrgSingleton r i = precisionAtHit r i := by
  rw [nrrgSingleton_eq_rr]
  simp only [reciprocalRank, precisionAtHit, div_eq_mul_inv, one_mul]

@[expose] def rrAt {m : ℕ} (r : Fin m → ℕ) (hm : 0 < m) : ℝ :=
  reciprocalRank r ⟨0, hm⟩

@[expose] def nrrgFirst {m : ℕ} (r : Fin m → ℕ) (hm : 0 < m) : ℝ :=
  nrrgSingleton r ⟨0, hm⟩

private lemma uniform_rpow_jensen {m : ℕ} (p : Fin m → ℝ)
    (hm : 0 < m) (hp : ∀ i, 0 ≤ p i) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (∑ i : Fin m, p i ^ t) ≤
      (m : ℝ) * ((∑ i : Fin m, p i) / (m : ℝ)) ^ t := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hw : (∑ _i : Fin m, (m : ℝ)⁻¹) = 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using (mul_inv_cancel₀ hmR.ne')
  have hj := (Real.concaveOn_rpow ht₀ ht₁).le_map_sum
    (t := Finset.univ) (w := fun _ : Fin m => (m : ℝ)⁻¹) (p := p)
    (fun _ _ => inv_nonneg.mpr hmR.le) hw (fun i _ => hp i)
  have hj' :
      (∑ i : Fin m, p i ^ t) / (m : ℝ) ≤
        ((∑ i : Fin m, p i) / (m : ℝ)) ^ t := by
    simpa only [smul_eq_mul, div_eq_inv_mul, Finset.mul_sum] using hj
  simpa only [mul_comm] using (div_le_iff₀ hmR).mp hj'

set_option maxHeartbeats 1500000 in
-- The full statement includes each equality and inequality in the display.
theorem updated_unified_chain {m C K : ℕ} (r : Fin m → ℕ)
    (hm : 0 < m) (hmD : m ≤ min C K) (hmono : StrictMono r)
    (hfit : ∀ i, i.val + 1 ≤ r i) (hcutoff : ∀ i, r i ≤ K)
    (β α : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hα : 1 ≤ α) :
    let D := min C K
    let first : Fin m := ⟨0, hm⟩
    let last : Fin m := ⟨m - 1, by omega⟩
    0 < reciprocalRank r last ∧
    Tendsto (A r) atBot (𝓝 (reciprocalRank r last)) ∧
    reciprocalRank r last ≤ A r β ∧
    A r β = S r 1 β / H m (β - 1) ∧
    S r 1 β / H m (β - 1) ≤ reciprocalRank r first ∧
    Tendsto (A r) atTop (𝓝 (reciprocalRank r first)) ∧
    reciprocalRank r first = rrAt r hm ∧
    rrAt r hm = nrrgFirst r hm ∧
    nrrgFirst r hm ≤ (m : ℝ) * A r 1 ∧
    (m : ℝ) * A r 1 = H m 0 * A r 1 ∧
    H m 0 * A r 1 = S r 1 1 ∧
    S r 1 1 = H D 1 * degreeOneNormalizedRankGain r D ∧
    H D 1 * degreeOneNormalizedRankGain r D ≤ S r 1 β ∧
    S r 1 β = (∑ i : Fin m, powerLawWeight (hitOrder i) β * precisionAtHit r i) ∧
    S r 1 β ≤ S r 1 0 ∧
    S r 1 0 = (∑ i : Fin m, hitOrder i * nrrgSingleton r i) ∧
    (∑ i : Fin m, hitOrder i * nrrgSingleton r i) =
      (∑ i : Fin m, precisionAtHit r i) ∧
    (∑ i : Fin m, precisionAtHit r i) = (C : ℝ) * averagePrecisionAt r C ∧
    (C : ℝ) * averagePrecisionAt r C =
      (D : ℝ) * nrrgZero m D - (∑ i : Fin m, (1 - precisionAtHit r i)) ∧
    (∑ i : Fin m, (1 - precisionAtHit r i)) =
      (C : ℝ) * (recallAt m C - averagePrecisionAt r C) ∧
    (D : ℝ) * nrrgZero m D - (∑ i : Fin m, (1 - precisionAtHit r i)) ≤
      S r (1 / α) (1 - 1 / α) ∧
    S r (1 / α) (1 - 1 / α) =
      (∑ i : Fin m, precisionAtHit r i ^ (1 / α : ℝ)) ∧
    (∑ i : Fin m, precisionAtHit r i ^ (1 / α : ℝ)) ≤
      (m : ℝ) * (averagePrecisionAt r C / recallAt m C) ^ (1 / α : ℝ) ∧
    (m : ℝ) * (averagePrecisionAt r C / recallAt m C) ^ (1 / α : ℝ) ≤ S r 0 1 ∧
    Tendsto (fun a : ℝ => S r (1 / a) (1 - 1 / a)) atTop (𝓝 (S r 0 1)) ∧
    S r 0 1 = (D : ℝ) * nrrgZero m D ∧
    (D : ℝ) * nrrgZero m D = (C : ℝ) * recallAt m C ∧
    (C : ℝ) * recallAt m C = (K : ℝ) * precisionAt m K ∧
    (K : ℝ) * precisionAt m K = (m : ℝ) ∧
    (m : ℝ) ≤ (D : ℝ) := by
  dsimp only
  obtain ⟨hmC, hmK⟩ := le_min_iff.mp hmD
  obtain ⟨hBot, hlo, hhi, hTop, hFirstS, hSrr, hrrN, hS1β, hβsum,
    hSβ0, hAP, hAPBal, hBalSum, _, hLim, hEnd, hNRec, hRecPrec, hPrec⟩ :=
    unified_chain r hm hmC hmK hmono hfit hcutoff β α hβ₀ hβ₁ hα
  have hr (i : Fin m) : 0 < r i := by
    have hi := hfit i
    omega
  have hrR (i : Fin m) : 0 < (r i : ℝ) := by exact_mod_cast hr i
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hC : (C : ℝ) ≠ 0 := by
    exact_mod_cast (show C ≠ 0 by omega)
  have hp₀ (i : Fin m) : 0 ≤ precisionAtHit r i :=
    div_nonneg (hitOrder_pos i).le (hrR i).le
  have hp₁ (i : Fin m) : precisionAtHit r i ≤ 1 := by
    apply (div_le_one (hrR i)).mpr
    unfold hitOrder
    exact_mod_cast hfit i
  have hαpos : 0 < α := by linarith
  have ht₀ : 0 ≤ 1 / α := (one_div_pos.mpr hαpos).le
  have ht₁ : 1 / α ≤ 1 := (div_le_one hαpos).mpr hα
  have hAS := A_eq_S_div_H r hr β
  have hbridge : H m 0 * A r 1 = S r 1 1 := by
    rw [A_eq_S_div_H r hr 1, sub_self, H_zero]
    exact mul_div_cancel₀ _ hmR.ne'
  have hScale := hSrr.trans hrrN
  rw [← H_one] at hScale
  have hSumAP : (∑ i : Fin m, precisionAtHit r i) = (C : ℝ) * averagePrecisionAt r C :=
    (mul_div_cancel₀ _ hC).symm
  have hHitSum : (∑ i : Fin m, hitOrder i * nrrgSingleton r i) =
      (∑ i : Fin m, precisionAtHit r i) :=
    Finset.sum_congr rfl (fun i _ => hitOrder_mul_nrrgSingleton r i)
  have hNm := hNRec.trans (hRecPrec.trans hPrec)
  have hEndm := hEnd.trans hNm
  have hShortfall : (∑ i : Fin m, (1 - precisionAtHit r i)) =
      (m : ℝ) - ∑ i : Fin m, precisionAtHit r i := by
    rw [Finset.sum_sub_distrib]
    simp
  have hAPShort : (C : ℝ) * averagePrecisionAt r C =
      ((min C K : ℕ) : ℝ) * nrrgZero m (min C K) -
        (∑ i : Fin m, (1 - precisionAtHit r i)) := by
    rw [hNm, hShortfall]
    linarith only [hSumAP]
  have hRecallm := hRecPrec.trans hPrec
  have hShortRec : (∑ i : Fin m, (1 - precisionAtHit r i)) =
      (C : ℝ) * (recallAt m C - averagePrecisionAt r C) := by
    rw [hShortfall, mul_sub, hRecallm, ← hSumAP]
  have hAvg : averagePrecisionAt r C / recallAt m C =
      (∑ i : Fin m, precisionAtHit r i) / (m : ℝ) := by
    unfold averagePrecisionAt recallAt
    field_simp [hC, hmR.ne']
  have hAvg₀ : 0 ≤ averagePrecisionAt r C / recallAt m C := by
    rw [hAvg]
    exact div_nonneg (Finset.sum_nonneg fun i _ => hp₀ i) hmR.le
  have hAvg₁ : averagePrecisionAt r C / recallAt m C ≤ 1 := by
    rw [hAvg, div_le_one hmR]
    calc
      (∑ i : Fin m, precisionAtHit r i) ≤ ∑ _i : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => hp₁ i
      _ = (m : ℝ) := by simp
  refine ⟨one_div_pos.mpr (hrR _), hBot, hlo, hAS, ?_, hTop, rfl, ?_, ?_,
    ?_, hbridge, hScale, ?_, hβsum, hSβ0, ?_, hHitSum, hSumAP, hAPShort,
    hShortRec, ?_, hBalSum, ?_, ?_, hLim, hEnd, hNRec, hRecPrec, hPrec, ?_⟩
  · exact hAS.symm.le.trans hhi
  · exact (nrrgSingleton_eq_rr r ⟨0, hm⟩).symm
  · unfold nrrgFirst
    rw [nrrgSingleton_eq_rr]
    calc
      _ ≤ S r 1 1 := hFirstS
      _ = H m 0 * A r 1 := hbridge.symm
      _ = _ := by rw [H_zero]
  · rw [H_zero]
  · exact hScale.symm.le.trans hS1β
  · exact hAP.trans (hSumAP.symm.trans hHitSum.symm)
  · exact (hAP.trans hAPShort).symm.le.trans hAPBal
  · rw [hAvg]
    exact uniform_rpow_jensen (precisionAtHit r) hm hp₀ ht₀ ht₁
  · rw [hEndm]
    calc
      _ ≤ (m : ℝ) * (1 : ℝ) ^ (1 / α : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hAvg₀ hAvg₁ ht₀) hmR.le
      _ = _ := by simp
  · exact_mod_cast hmD

-- Total scores for a ranking with no hits.
@[expose] def rrFirstOrZero {m : ℕ} (r : Fin m → ℕ) : ℝ :=
  if hm : 0 < m then rrAt r hm else 0

@[expose] def rrAtOrZero {m : ℕ} (r : Fin m → ℕ) : ℝ :=
  rrFirstOrZero r

@[expose] def rrLastOrZero {m : ℕ} (r : Fin m → ℕ) : ℝ :=
  if hm : 0 < m then reciprocalRank r ⟨m - 1, by omega⟩ else 0

@[expose] def nrrgFirstOrZero {m : ℕ} (r : Fin m → ℕ) : ℝ :=
  if hm : 0 < m then nrrgFirst r hm else 0

@[expose] def normalizedGainOrZero {m : ℕ} (r : Fin m → ℕ) (b : ℝ) : ℝ :=
  if 0 < m then S r 1 b / H m (b - 1) else 0

@[expose] def jensenBoundOrZero {m : ℕ} (r : Fin m → ℕ) (C : ℕ) (α : ℝ) : ℝ :=
  if 0 < m then (m : ℝ) * (averagePrecisionAt r C / recallAt m C) ^ (1 / α : ℝ) else 0

set_option maxHeartbeats 1500000 in
-- The full statement includes each equality and inequality in the display.
theorem unified_chain_with_zero {m C K : ℕ} (r : Fin m → ℕ)
    (_hC : 0 < C) (_hK : 0 < K) (hmD : m ≤ min C K) (hmono : StrictMono r)
    (hfit : ∀ i, i.val + 1 ≤ r i) (hcutoff : ∀ i, r i ≤ K)
    (β α : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hα : 1 ≤ α) :
    let D := min C K
    0 ≤ rrLastOrZero r ∧
    (0 < rrLastOrZero r ↔ 0 < m) ∧
    Tendsto (A r) atBot (𝓝 (rrLastOrZero r)) ∧
    rrLastOrZero r ≤ A r β ∧
    A r β = normalizedGainOrZero r β ∧
    normalizedGainOrZero r β ≤ rrFirstOrZero r ∧
    Tendsto (A r) atTop (𝓝 (rrFirstOrZero r)) ∧
    rrFirstOrZero r = rrAtOrZero r ∧
    rrAtOrZero r = nrrgFirstOrZero r ∧
    nrrgFirstOrZero r ≤ (m : ℝ) * A r 1 ∧
    (m : ℝ) * A r 1 = H m 0 * A r 1 ∧
    H m 0 * A r 1 = S r 1 1 ∧
    S r 1 1 = H D 1 * degreeOneNormalizedRankGain r D ∧
    H D 1 * degreeOneNormalizedRankGain r D ≤ S r 1 β ∧
    S r 1 β = (∑ i : Fin m, powerLawWeight (hitOrder i) β * precisionAtHit r i) ∧
    S r 1 β ≤ S r 1 0 ∧
    S r 1 0 = (∑ i : Fin m, hitOrder i * nrrgSingleton r i) ∧
    (∑ i : Fin m, hitOrder i * nrrgSingleton r i) =
      (∑ i : Fin m, precisionAtHit r i) ∧
    (∑ i : Fin m, precisionAtHit r i) = (C : ℝ) * averagePrecisionAt r C ∧
    (C : ℝ) * averagePrecisionAt r C =
      (D : ℝ) * nrrgZero m D - (∑ i : Fin m, (1 - precisionAtHit r i)) ∧
    (∑ i : Fin m, (1 - precisionAtHit r i)) =
      (C : ℝ) * (recallAt m C - averagePrecisionAt r C) ∧
    (D : ℝ) * nrrgZero m D - (∑ i : Fin m, (1 - precisionAtHit r i)) ≤
      S r (1 / α) (1 - 1 / α) ∧
    S r (1 / α) (1 - 1 / α) =
      (∑ i : Fin m, precisionAtHit r i ^ (1 / α : ℝ)) ∧
    (∑ i : Fin m, precisionAtHit r i ^ (1 / α : ℝ)) ≤
      jensenBoundOrZero r C α ∧
    jensenBoundOrZero r C α ≤ S r 0 1 ∧
    Tendsto (fun a : ℝ => S r (1 / a) (1 - 1 / a)) atTop (𝓝 (S r 0 1)) ∧
    S r 0 1 = (D : ℝ) * nrrgZero m D ∧
    (D : ℝ) * nrrgZero m D = (C : ℝ) * recallAt m C ∧
    (C : ℝ) * recallAt m C = (K : ℝ) * precisionAt m K ∧
    (K : ℝ) * precisionAt m K = (m : ℝ) ∧
    (m : ℝ) ≤ (D : ℝ) := by
  dsimp only
  by_cases hm : 0 < m
  · have h := updated_unified_chain r hm hmD hmono hfit hcutoff β α hβ₀ hβ₁ hα
    dsimp only at h
    have hLast : 0 < rrLastOrZero r := by
      simpa only [rrLastOrZero, dite_eq_left hm] using h.1
    refine ⟨hLast.le, iff_of_true hLast hm, ?_⟩
    simpa only [rrLastOrZero, rrFirstOrZero, rrAtOrZero, nrrgFirstOrZero,
      normalizedGainOrZero, jensenBoundOrZero, dite_eq_left hm, ite_eq_left hm, rrAt] using h.2
  · have hmZero : m = 0 := by omega
    subst m
    have hBot : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (𝓝 0) := tendsto_const_nhds
    have hTop : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have hA : A r = fun _ : ℝ => (0 : ℝ) := by
      funext b
      simp [A]
    rw [hA]
    simp [rrLastOrZero, rrFirstOrZero, rrAtOrZero, nrrgFirstOrZero, normalizedGainOrZero,
      jensenBoundOrZero, S, degreeOneNormalizedRankGain, nrrgZero,
      averagePrecisionAt, recallAt, precisionAt, hBot, hTop]

-- Hit order j is represented by i.val + 1.
@[expose] def hitOrderGain {m : ℕ} (r : Fin m → ℕ) (θ : ℝ) : ℝ :=
  ∑ i : Fin m, hitOrder i ^ θ * reciprocalRank r i

@[expose] def reciprocalRankLoss {m : ℕ} (r : Fin m → ℕ) (i : Fin m) : ℝ :=
  1 / hitOrder i - reciprocalRank r i

private lemma hitOrder_ge_one {m : ℕ} (i : Fin m) : 1 ≤ hitOrder i := by
  unfold hitOrder
  have hi : 0 ≤ (i.val : ℝ) := by positivity
  linarith

private lemma rank_ge_hitOrder {m : ℕ} (r : Fin m → ℕ)
    (hfit : ∀ i, i.val + 1 ≤ r i) (i : Fin m) :
    hitOrder i ≤ (r i : ℝ) := by
  unfold hitOrder
  exact_mod_cast hfit i

private lemma fitted_rank_pos {m : ℕ} (r : Fin m → ℕ)
    (hfit : ∀ i, i.val + 1 ≤ r i) (i : Fin m) : 0 < r i := by
  have hi := hfit i
  omega

private lemma reciprocalRankLoss_nonneg {m : ℕ} (r : Fin m → ℕ)
    (hfit : ∀ i, i.val + 1 ≤ r i) (i : Fin m) :
    0 ≤ reciprocalRankLoss r i :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (hitOrder_pos i) (rank_ge_hitOrder r hfit i))

private lemma hitOrder_rpow_ge_one {m : ℕ} (i : Fin m) {θ : ℝ} (hθ : 0 ≤ θ) :
    1 ≤ hitOrder i ^ θ := by
  rw [Real.rpow_def_of_pos (hitOrder_pos i), ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (mul_nonneg (Real.log_nonneg (hitOrder_ge_one i)) hθ)

lemma S_eq_hitOrderGain {m : ℕ} (r : Fin m → ℕ)
    (hr : ∀ i, 0 < r i) (θ : ℝ) :
    S r 1 (1 - θ) = hitOrderGain r θ := by
  unfold S hitOrderGain
  apply Finset.sum_congr rfl
  intro i _
  have hri : 0 < (r i : ℝ) := by exact_mod_cast hr i
  rw [show (1 : ℝ) - (1 - θ) = θ by ring, one_mul, Real.exp_sub,
    Real.exp_log hri, Real.rpow_def_of_pos (hitOrder_pos i)]
  unfold reciprocalRank
  ring_nf

lemma H_eq_ideal_hitOrderGain (m : ℕ) (θ : ℝ) :
    H m (1 - θ) = ∑ i : Fin m, hitOrder i ^ θ * (1 / hitOrder i) := by
  unfold H powerLawWeight
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.rpow_def_of_pos (hitOrder_pos i)]
  have hinv : 1 / hitOrder i = Real.exp (-Real.log (hitOrder i)) := by
    rw [Real.exp_neg, Real.exp_log (hitOrder_pos i), one_div]
  rw [hinv, ← Real.exp_add]
  congr 1
  ring

theorem hitOrder_weighted_loss {m : ℕ} (r : Fin m → ℕ)
    (hr : ∀ i, 0 < r i) (θ : ℝ) :
    H m (1 - θ) - S r 1 (1 - θ) =
      ∑ i : Fin m, hitOrder i ^ θ * reciprocalRankLoss r i := by
  rw [H_eq_ideal_hitOrderGain, S_eq_hitOrderGain r hr]
  unfold hitOrderGain reciprocalRankLoss
  simp only [mul_sub, Finset.sum_sub_distrib]

lemma reciprocalRankLoss_sum {m : ℕ} (r : Fin m → ℕ) (hr : ∀ i, 0 < r i) :
    (∑ i : Fin m, reciprocalRankLoss r i) = H m 1 - S r 1 1 := by
  rw [H_one, S_one_one r hr]
  simp only [reciprocalRankLoss, idealReciprocalRankGain, Finset.sum_sub_distrib]

theorem hitOrder_bound_slack {m : ℕ} (r : Fin m → ℕ)
    (hr : ∀ i, 0 < r i) (θ : ℝ) :
    H m (1 - θ) - H m 1 - (S r 1 (1 - θ) - S r 1 1) =
      ∑ i : Fin m, (hitOrder i ^ θ - 1) * reciprocalRankLoss r i := by
  calc
    _ = (H m (1 - θ) - S r 1 (1 - θ)) - (H m 1 - S r 1 1) := by ring
    _ = _ := by
      rw [hitOrder_weighted_loss r hr, ← reciprocalRankLoss_sum r hr]
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]

theorem hitOrder_ideal_gain_bound {m : ℕ} (r : Fin m → ℕ)
    (hfit : ∀ i, i.val + 1 ≤ r i) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    S r 1 1 ≤ S r 1 (1 - θ) ∧
    S r 1 (1 - θ) = hitOrderGain r θ ∧
    S r 1 (1 - θ) ≤ S r 1 1 + H m (1 - θ) - H m 1 ∧
    S r 1 1 + H m (1 - θ) - H m 1 ≤ H m (1 - θ) ∧
    H m (1 - θ) ≤ (m : ℝ) := by
  have hr := fitted_rank_pos r hfit
  have hSlack := hitOrder_bound_slack r hr θ
  have hNonneg : 0 ≤ ∑ i : Fin m, (hitOrder i ^ θ - 1) * reciprocalRankLoss r i :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hitOrder_rpow_ge_one i hθ₀))
        (reciprocalRankLoss_nonneg r hfit i)
  have hBase : S r 1 1 ≤ H m 1 := by
    have hsum := Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => reciprocalRankLoss_nonneg r hfit i)
    rw [reciprocalRankLoss_sum r hr] at hsum
    exact sub_nonneg.mp hsum
  refine ⟨?_, S_eq_hitOrderGain r hr θ, ?_, ?_, ?_⟩
  · rw [S_one_one r hr, S_eq_hitOrderGain r hr]
    unfold hitOrderGain
    apply Finset.sum_le_sum
    intro i _
    have hri : 0 < (r i : ℝ) := by exact_mod_cast hr i
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hitOrder_rpow_ge_one i hθ₀)
        (show 0 ≤ reciprocalRank r i from (one_div_pos.mpr hri).le)
  · linarith only [hSlack, hNonneg]
  · linarith only [hBase]
  · unfold H
    calc
      _ ≤ ∑ _i : Fin m, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        unfold powerLawWeight
        calc
          _ ≤ Real.exp 0 := Real.exp_le_exp.mpr
            (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hθ₁])
              (Real.log_nonneg (hitOrder_ge_one i)))
          _ = 1 := Real.exp_zero
      _ = _ := by simp

theorem hitOrder_zero_endpoints {m : ℕ} (r : Fin m → ℕ) :
    S r 1 (1 - 0) = S r 1 1 ∧
    S r 1 1 + H m (1 - 0) - H m 1 = S r 1 1 := by
  constructor
  · simp
  · simp

theorem hitOrder_upper_eq_iff {m : ℕ} (r : Fin m → ℕ)
    (hfit : ∀ i, i.val + 1 ≤ r i) (θ : ℝ) (hθ : 0 < θ) :
    S r 1 (1 - θ) = S r 1 1 + H m (1 - θ) - H m 1 ↔
      ∀ i : Fin m, 0 < i.val → r i = i.val + 1 := by
  have hr := fitted_rank_pos r hfit
  have hSlack := hitOrder_bound_slack r hr θ
  have hNonneg (i : Fin m) : 0 ≤ (hitOrder i ^ θ - 1) * reciprocalRankLoss r i :=
    mul_nonneg (sub_nonneg.mpr (hitOrder_rpow_ge_one i hθ.le))
      (reciprocalRankLoss_nonneg r hfit i)
  constructor
  · intro he i hi
    have hsum : (∑ j : Fin m, (hitOrder j ^ θ - 1) * reciprocalRankLoss r j) = 0 := by
      linarith only [he, hSlack]
    have hle : (hitOrder i ^ θ - 1) * reciprocalRankLoss r i ≤
        ∑ j : Fin m, (hitOrder j ^ θ - 1) * reciprocalRankLoss r j :=
      Finset.single_le_sum (fun j _ => hNonneg j) (Finset.mem_univ i)
    rw [hsum] at hle
    have hz := le_antisymm hle (hNonneg i)
    have hj : 1 < hitOrder i := by
      have hiR : 0 < (i.val : ℝ) := by exact_mod_cast hi
      unfold hitOrder
      linarith
    have hw : 1 < hitOrder i ^ θ := by
      rw [Real.rpow_def_of_pos (hitOrder_pos i), ← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (mul_pos (Real.log_pos hj) hθ)
    have hl := (mul_eq_zero.mp hz).resolve_left (sub_pos.mpr hw).ne'
    have hrec : 1 / hitOrder i = 1 / (r i : ℝ) := sub_eq_zero.mp hl
    have hri : 0 < (r i : ℝ) := by exact_mod_cast hr i
    have hrank : (r i : ℝ) = hitOrder i := by
      have hcross := (div_eq_div_iff (ne_of_gt (hitOrder_pos i)) (ne_of_gt hri)).mp hrec
      simpa only [one_mul] using hcross
    unfold hitOrder at hrank
    exact_mod_cast hrank
  · intro he
    have hsum : (∑ i : Fin m, (hitOrder i ^ θ - 1) * reciprocalRankLoss r i) = 0 := by
      calc
        _ = ∑ _i : Fin m, (0 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : 0 < i.val
          · have hri : (r i : ℝ) = hitOrder i := by
              unfold hitOrder
              exact_mod_cast he i hi
            simp [reciprocalRankLoss, reciprocalRank, hri]
          · have hzero : i.val = 0 := by omega
            simp [hitOrder, hzero]
        _ = _ := by simp
    linarith only [hsum, hSlack]

theorem ap_hitOrder_shortfall {m C K : ℕ} (r : Fin m → ℕ)
    (hC : 0 < C) (hK : 0 < K) (hfit : ∀ i, i.val + 1 ≤ r i) :
    let D := min C K
    S r 1 0 = (C : ℝ) * averagePrecisionAt r C ∧
    H m 0 = (C : ℝ) * recallAt m C ∧
    (C : ℝ) * (recallAt m C - averagePrecisionAt r C) =
      (∑ i : Fin m, hitOrder i * reciprocalRankLoss r i) ∧
    H m 1 - H D 1 * degreeOneNormalizedRankGain r D ≤
      (∑ i : Fin m, hitOrder i * reciprocalRankLoss r i) := by
  dsimp only
  have hr := fitted_rank_pos r hfit
  have hCn : (C : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hC)
  have hH : idealReciprocalRankGain (min C K) ≠ 0 :=
    ne_of_gt (idealReciprocalRankGain_pos (lt_min hC hK))
  have hAP : S r 1 0 = (C : ℝ) * averagePrecisionAt r C := by
    rw [S_one r hr]
    simpa [powerLawWeight, averagePrecisionAt] using
      (mul_div_cancel₀ (∑ i : Fin m, precisionAtHit r i) hCn).symm
  have hRec : H m 0 = (C : ℝ) * recallAt m C := by
    rw [H_zero]
    exact (mul_div_cancel₀ _ hCn).symm
  have hLoss := hitOrder_weighted_loss r hr 1
  simp only [sub_self, Real.rpow_one] at hLoss
  have hScale : H (min C K) 1 * degreeOneNormalizedRankGain r (min C K) = S r 1 1 := by
    rw [H_one, S_one_one r hr]
    exact mul_div_cancel₀ _ hH
  have hBound := (hitOrder_ideal_gain_bound r hfit 1 (by norm_num) le_rfl).2.2.1
  rw [sub_self] at hBound
  refine ⟨hAP, hRec, ?_, ?_⟩
  · rw [mul_sub, ← hRec, ← hAP, hLoss]
  · rw [hScale, ← hLoss]
    linarith only [hBound]

#print axioms hitOrder_ideal_gain_bound
#print axioms hitOrder_weighted_loss
#print axioms hitOrder_bound_slack
#print axioms hitOrder_upper_eq_iff
#print axioms ap_hitOrder_shortfall

#print axioms unified_chain_with_zero

#print axioms updated_unified_chain

#print axioms A_original_formula
#print axioms A_atTop
#print axioms A_atBot
#print axioms unified_chain

end

end NRRGChain.HitOrderWeighting
