import NRRG.Calibration.Feasible.FixedDeficit.Subsequence
import Mathlib.Topology.Sequences

/-! Collection I — Phase III.4E.4B.2: global fixed-deficit variational theorem. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

theorem fixedDeficitApproximateMin_degree {d : ℕ} (hd : 1 ≤ d)
    {tau : ℝ} (ht : 0 < tau)
    (hm : ∀ u : ℝ, 0 ≤ u → feasibleFixedDeficitRisk d tau ≤ feasibleFixedDeficitRisk d u)
    {s : ℕ → ℝ}
    (hs : Tendsto (fun C => feasibleFullMSE C (C - d) (s C) -
      feasibleOptimalRisk C (C - d)) atTop (𝓝 0)) :
    Tendsto (fun C : ℕ => -s C / (C : ℝ)) atTop (𝓝 tau) := by
  obtain ⟨a, b, ha, hab, hc⟩ := fixedDeficitApproximateMin_compact hd hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  let v : ℕ → ℝ := fun C => -s C / (C : ℝ)
  apply Metric.tendsto_nhds.2
  intro e he
  by_contra hn
  have hf : ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∀ n, N ≤ phi n ∧ e ≤ dist (v (phi n)) tau := by
    have hbad : ∀ k : ℕ, ∃ j ≥ k, N ≤ j ∧ e ≤ dist (v j) tau := by
      intro k
      by_contra hh
      apply hn
      filter_upwards [eventually_ge_atTop (max k N)] with j hj
      by_contra hj'
      exact hh ⟨j, le_trans (le_max_left _ _) hj, le_trans (le_max_right _ _) hj, le_of_not_gt hj'⟩
    classical
    let f : ℕ → ℕ := fun k => Classical.choose (hbad k)
    have hf' : ∀ k, k ≤ f k ∧ N ≤ f k ∧ e ≤ dist (v (f k)) tau :=
      fun k => Classical.choose_spec (hbad k)
    let phi : ℕ → ℕ := Nat.rec (f N) (fun _ j => f (j + 1))
    refine ⟨phi, strictMono_nat_of_lt_succ (fun n => ?_), ?_⟩
    · change phi n < f (phi n + 1)
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (hf' _).1
    · intro n
      cases n with
      | zero => exact (hf' N).2
      | succ n => exact (hf' (phi n + 1)).2
  obtain ⟨phi, hphi, hbad⟩ := hf
  have hmem : ∀ n, v (phi n) ∈ Set.Icc a b := fun n => hN _ (hbad n).1
  obtain ⟨x, hx, psi, hpsi, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  let chi := phi ∘ psi
  have hchi : StrictMono chi := hphi.comp hpsi
  have hv : Tendsto (fun n => -s (chi n) / (chi n : ℝ)) atTop (𝓝 x) := hlim
  have hr := fixedDeficitRisk_subsequence_tendsto hchi (ha.trans_le hx.1) hv d
  have htop : Tendsto chi atTop atTop := hchi.tendsto_atTop
  have hrec := ((fixedDeficitRecovery_tendsto d ht).add hs).comp htop
  rw [add_zero] at hrec
  have hle : feasibleFixedDeficitRisk d x ≤ feasibleFixedDeficitRisk d tau := by
    apply le_of_tendsto_of_tendsto hr hrec
    exact Eventually.of_forall (fun n => by
      change feasibleFullMSE (chi n) (chi n - d) (s (chi n)) ≤
        feasibleFullMSE (chi n) (chi n - d) (-((chi n : ℝ) * tau)) +
        (feasibleFullMSE (chi n) (chi n - d) (s (chi n)) - feasibleOptimalRisk (chi n) (chi n - d))
      have h := fixedDeficitOptimalRisk_le (chi n) d (-((chi n : ℝ) * tau))
      linarith)
  have hminx : 0 ≤ x ∧ ∀ u : ℝ, 0 ≤ u → feasibleFixedDeficitRisk d x ≤
      feasibleFixedDeficitRisk d u :=
    ⟨(ha.trans_le hx.1).le, fun u hu => hle.trans (hm u hu)⟩
  obtain ⟨z, _, hz⟩ := fixedDeficitRisk_existsUnique_min hd
  have heq : x = tau := (hz x hminx).trans (hz tau ⟨ht.le, hm⟩).symm
  subst x
  have hclose := Metric.tendsto_nhds.1 hv e he
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hclose] with n h
    exact (not_lt_of_ge (hbad (psi n)).2) h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfalse
  exact hN N le_rfl

theorem fixedDeficitApproximateMin_exists (d : ℕ) :
    ∃ s : ℕ → ℝ, Tendsto (fun C => feasibleFullMSE C (C - d) (s C) -
      feasibleOptimalRisk C (C - d)) atTop (𝓝 0) := by
  classical
  have h : ∀ C : ℕ, ∃ s : ℝ, feasibleFullMSE C (C - d) s <
      feasibleOptimalRisk C (C - d) + 1 / ((C : ℝ) + 1) := by
    intro C
    have hp : 0 < 1 / ((C : ℝ) + 1) := by positivity
    by_contra hn
    push Not at hn
    have hb : feasibleOptimalRisk C (C - d) + 1 / ((C : ℝ) + 1) ≤
        feasibleOptimalRisk C (C - d) := by
      unfold feasibleOptimalRisk
      apply le_csInf (Set.range_nonempty _)
      rintro y ⟨s, rfl⟩
      exact hn s
    linarith
  choose s hs using h
  refine ⟨s, ?_⟩
  have hzero : Tendsto (fun C : ℕ => 1 / ((C : ℝ) + 1)) atTop (𝓝 0) := by
    have hc : Tendsto (fun C : ℕ => (C : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ))
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp hc
  exact squeeze_zero (fun C => sub_nonneg.mpr (fixedDeficitOptimalRisk_le C d (s C)))
    (fun C => by linarith [hs C]) hzero

theorem fixedDeficitOptimalRisk_tendsto {d : ℕ} (hd : 1 ≤ d)
    {tau : ℝ} (ht : 0 < tau)
    (hm : ∀ u : ℝ, 0 ≤ u → feasibleFixedDeficitRisk d tau ≤ feasibleFixedDeficitRisk d u) :
    Tendsto (fun C : ℕ => feasibleOptimalRisk C (C - d)) atTop
      (𝓝 (feasibleFixedDeficitRisk d tau)) := by
  obtain ⟨s, hs⟩ := fixedDeficitApproximateMin_exists d
  have hv := fixedDeficitApproximateMin_degree hd ht hm hs
  have hr := feasibleFixedDeficitRisk_tendsto (p := fun C => -s C) ht hv d
  simp only [neg_neg] at hr
  have hh := hr.sub hs
  rw [sub_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall (fun C => by
    change feasibleFullMSE C (C - d) (s C) -
      (feasibleFullMSE C (C - d) (s C) - feasibleOptimalRisk C (C - d)) = _
    ring)

theorem fixedDeficitApproximateMin_iff {d : ℕ} (hd : 1 ≤ d)
    {tau : ℝ} (ht : 0 < tau)
    (hm : ∀ u : ℝ, 0 ≤ u → feasibleFixedDeficitRisk d tau ≤ feasibleFixedDeficitRisk d u)
    (s : ℕ → ℝ) :
    Tendsto (fun C => feasibleFullMSE C (C - d) (s C) -
      feasibleOptimalRisk C (C - d)) atTop (𝓝 0) ↔
    Tendsto (fun C : ℕ => -s C / (C : ℝ)) atTop (𝓝 tau) := by
  constructor
  · exact fixedDeficitApproximateMin_degree hd ht hm
  · intro hv
    have hr := feasibleFixedDeficitRisk_tendsto (p := fun C => -s C) ht hv d
    simp only [neg_neg] at hr
    simpa only [sub_self] using hr.sub (fixedDeficitOptimalRisk_tendsto hd ht hm)

end
end NRRGProportionalCutoff
