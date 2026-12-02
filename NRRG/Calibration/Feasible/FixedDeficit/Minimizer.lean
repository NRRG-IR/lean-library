import NRRG.Calibration.Feasible.FixedDeficit.Equilibrium
import Mathlib.Analysis.Calculus.MeanValue

/-! Collection I — Phase III.4E.2: unique limiting risk minimizer. -/
namespace NRRGProportionalCutoff
noncomputable section

theorem fixedDeficitBalance_continuousOn (d : ℕ) :
    ContinuousOn (fixedDeficitBalance d) (Set.Icc (0 : ℝ) 1) := by
  unfold fixedDeficitBalance
  apply ContinuousOn.mul (continuous_id.pow _).continuousOn
  have hf : ContinuousOn (fun t : ℝ => t / (1 + t)) (Set.Icc 0 1) :=
    continuous_id.continuousOn.div (continuous_const.add continuous_id).continuousOn
      (fun t ht => by
        change (1 : ℝ) + t ≠ 0
        exact ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num) ht.1))
  exact ((continuous_const.mul continuous_id).continuousOn.add
    (continuous_const.continuousOn.mul hf)).sub (hf.pow 2)

theorem fixedDeficitEquilibrium_existsUnique {d : ℕ} (hd : 1 ≤ d) :
    ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧
      fixedDeficitBalance d t = 3 * (d : ℝ) / 2 := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlo : fixedDeficitBalance d 0 < 3 * (d : ℝ) / 2 := by
    rw [fixedDeficitBalance_zero]; linarith
  have hhi := fixedDeficitBalance_one_gt hd
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    (fixedDeficitBalance_continuousOn d) ⟨hlo.le, hhi.le⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by intro h; subst t; linarith)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by intro h; subst t; linarith)
  refine ⟨t, ⟨⟨ht0, ht1⟩, he⟩, ?_⟩
  intro y hy
  exact (fixedDeficitBalance_strictMonoOn hd).injOn
    ⟨hy.1.1.le, hy.1.2.le⟩ ht (hy.2.trans he.symm)

theorem fixedDeficitRatioRisk_continuousOn (d : ℕ) :
    ContinuousOn (fixedDeficitRatioRisk d) (Set.Icc (0 : ℝ) 1) := by
  have hleft : Continuous (fun t : ℝ => 1 / 5 - t ^ d / 2) :=
    continuous_const.sub ((continuous_id.pow d).div_const 2)
  have hnum : Continuous (fun t : ℝ => t ^ (2 * d) * (3 + t)) :=
    (continuous_id.pow (2 * d)).mul (continuous_const.add continuous_id)
  have hden : Continuous (fun t : ℝ => 6 * (1 + t)) :=
    continuous_const.mul (continuous_const.add continuous_id)
  have hq : ContinuousOn (fun t : ℝ => t ^ (2 * d) * (3 + t) / (6 * (1 + t)))
      (Set.Icc 0 1) :=
    hnum.continuousOn.div hden.continuousOn (fun t ht => by
      change (6 : ℝ) * (1 + t) ≠ 0
      exact mul_ne_zero (by norm_num) (ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num) ht.1)))
  exact hleft.continuousOn.add hq

theorem fixedDeficitRatioRisk_hasDerivAt {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fixedDeficitRatioRisk d)
      (t ^ (d - 1) / 3 * (fixedDeficitBalance d t - 3 * (d : ℝ) / 2)) t := by
  have h1 : 1 + t ≠ 0 := by linarith
  have h6 : 6 * (1 + t) ≠ 0 := by positivity
  have hpow := (hasDerivAt_id t).pow d
  have hpow2 := (hasDerivAt_id t).pow (2 * d)
  have hnum := hpow2.mul ((hasDerivAt_const t (3 : ℝ)).add (hasDerivAt_id t))
  have hden := (hasDerivAt_const t (6 : ℝ)).mul
    ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
  have h := ((hasDerivAt_const t (1 / 5 : ℝ)).sub
    (hpow.div_const 2)).add (hnum.div hden h6)
  change HasDerivAt (fixedDeficitRatioRisk d) _ t at h
  convert h using 1
  change t ^ (d - 1) / 3 * (fixedDeficitBalance d t - 3 * (d : ℝ) / 2) =
    0 - (d : ℝ) * t ^ (d - 1) * 1 / 2 +
      (((((2 * d : ℕ) : ℝ) * t ^ (2 * d - 1) * 1 * (3 + t) +
        t ^ (2 * d) * (0 + 1)) * (6 * (1 + t))) -
        t ^ (2 * d) * (3 + t) * (0 * (1 + t) + 6 * (0 + 1))) /
        (6 * (1 + t)) ^ 2
  simp only [Nat.cast_mul, Nat.cast_ofNat, zero_add, mul_one, zero_mul]
  unfold fixedDeficitBalance
  have he : 2 * d - 1 = (d - 1) + (d - 1) + 1 := by omega
  have he' : 2 * d = (d - 1) + (d - 1) + 2 := by omega
  rw [he, he']
  simp only [pow_add, pow_one]
  field_simp [h1, h6]
  ring

theorem fixedDeficitRatioRisk_strict_min {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (he : fixedDeficitBalance d t = 3 * (d : ℝ) / 2)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hne : x ≠ t) :
    fixedDeficitRatioRisk d t < fixedDeficitRatioRisk d x := by
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  rcases lt_or_gt_of_ne hne with hxt | htx
  · have hm : StrictAntiOn (fixedDeficitRatioRisk d) (Set.Icc 0 t) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 t)
      · exact (fixedDeficitRatioRisk_continuousOn d).mono (fun y hy => ⟨hy.1, hy.2.trans ht.2.le⟩)
      · intro y hy
        rw [interior_Icc] at hy
        rw [(fixedDeficitRatioRisk_hasDerivAt hd hy.1).deriv]
        have hb := fixedDeficitBalance_strictMonoOn hd
          (show y ∈ Set.Icc (0 : ℝ) 1 from ⟨hy.1.le, hy.2.le.trans ht.2.le⟩) ht' hy.2
        rw [he] at hb
        exact mul_neg_of_pos_of_neg (div_pos (pow_pos hy.1 _) (by norm_num)) (sub_neg.mpr hb)
    exact hm ⟨hx.1, hxt.le⟩ ⟨ht.1.le, le_rfl⟩ hxt
  · have hm : StrictMonoOn (fixedDeficitRatioRisk d) (Set.Icc t 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc t 1)
      · exact (fixedDeficitRatioRisk_continuousOn d).mono (fun y hy => ⟨ht.1.le.trans hy.1, hy.2⟩)
      · intro y hy
        rw [interior_Icc] at hy
        have hy0 := ht.1.trans hy.1
        rw [(fixedDeficitRatioRisk_hasDerivAt hd hy0).deriv]
        have hb := fixedDeficitBalance_strictMonoOn hd ht'
          (show y ∈ Set.Icc (0 : ℝ) 1 from ⟨hy0.le, hy.2.le⟩) hy.1
        rw [he] at hb
        exact mul_pos (div_pos (pow_pos hy0 _) (by norm_num)) (sub_pos.mpr hb)
    exact hm ⟨le_rfl, ht.2.le⟩ ⟨htx.le, hx.2⟩ htx

theorem fixedDeficitRisk_existsUnique_min {d : ℕ} (hd : 1 ≤ d) :
    ∃! tau : ℝ, 0 ≤ tau ∧ ∀ u : ℝ, 0 ≤ u →
      feasibleFixedDeficitRisk d tau ≤ feasibleFixedDeficitRisk d u := by
  obtain ⟨t, ht, _⟩ := fixedDeficitEquilibrium_existsUnique hd
  let tau := -Real.log t
  have htau : 0 < tau := neg_pos.mpr (Real.log_neg ht.1.1 ht.1.2)
  have hexp : Real.exp (-tau) = t := by
    dsimp [tau]; rw [neg_neg, Real.exp_log ht.1.1]
  have hs : ∀ u : ℝ, 0 ≤ u → u ≠ tau →
      feasibleFixedDeficitRisk d tau < feasibleFixedDeficitRisk d u := by
    intro u hu hne
    rw [fixedDeficitRisk_eq_ratioRisk, fixedDeficitRisk_eq_ratioRisk, hexp]
    have hx : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)⟩
    apply fixedDeficitRatioRisk_strict_min hd ht.1 ht.2 hx
    intro h
    have h' : -u = -tau := Real.exp_injective (h.trans hexp.symm)
    exact hne (by linarith)
  refine ⟨tau, ⟨htau.le, ?_⟩, ?_⟩
  · intro u hu
    by_cases h : u = tau
    · rw [h]
    · exact (hs u hu h).le
  · intro u hu
    by_contra h
    exact (not_lt_of_ge (hu.2 tau htau.le)) (hs u hu.1 h)

end
end NRRGProportionalCutoff
