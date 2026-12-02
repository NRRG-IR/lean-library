import NRRG.Calibration.Feasible.Risk.CanonicalEquilibrium

/-! Collection I — Phase II.6: moving-degree optimality foundations. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

/-- Exact finite completion of the square, without dividing by a moment. -/
theorem feasibleFullProxyMSE_completed_square {C K : ℕ}
    (hk : 1 < K) (hKC : K ≤ C) (s : ℝ) :
    hitMoment K 2 * feasibleFullProxyMSE C K s =
      (hitMoment K 2 * feasibleFullTotal C K s -
        ((K : ℝ) / C) * hitMoment K 3)^2 +
      ((K : ℝ) / C)^2 * (hitMoment K 2 * hitMoment K 4 - hitMoment K 3 ^ 2) +
      hitMoment K 2 * (hitMoment K 1 - hitMoment K 2) * feasibleFullCorrection C K s := by
  rw [feasibleFullProxyMSE_subcapacity_closed hk hKC]
  ring

/-- A convergent amplitude identifies the degree by monotone bracketing.
The monotonicity hypothesis is eventual and applies to all real degrees. -/
theorem feasibleMovingDegree_tendsto_of_amplitude
    {K : ℕ → ℕ} {s : ℕ → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (hmono : ∀ᶠ C in atTop, Monotone (feasibleFullTotal C (K C)))
    (ha : Tendsto (fun C => feasibleFullTotal C (K C) (s C)) atTop (𝓝 (3 * κ / 4))) :
    Tendsto s atTop (𝓝 (feasibleCanonicalDegree κ)) := by
  let d := feasibleCanonicalDegree κ
  have hd : d < 0 := feasibleCanonicalDegree_neg hκ hκ1
  have hc : feasibleLimitTotal κ d = 3 * κ / 4 := feasibleCanonicalDegree_amplitude hκ hκ1
  have hfixed (t : ℝ) : Tendsto (fun C => feasibleFullTotal C (K C) t) atTop
      (𝓝 (feasibleLimitTotal κ t)) := by
    simpa only [feasibleFullTotal_eq, feasibleLimitTotal] using
      (feasible_harmonic_ratio_limit (s := t) hκ hr)
  have hstrict {u v : ℝ} (huv : u < v) (hv : v < 1) :
      feasibleLimitTotal κ u < feasibleLimitTotal κ v := by
    rw [feasibleLimitTotal, ite_eq_left (lt_trans huv hv), feasibleLimitTotal, ite_eq_left hv]
    exact Real.rpow_lt_rpow_of_exponent_gt hκ hκ1 (by linarith)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := min (ε / 2) (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hupper : d + δ < 1 := by
    have hh : δ ≤ 1 / 2 := min_le_right _ _
    linarith
  have hl := hstrict (show d - δ < d by linarith) (show d < 1 by linarith)
  have hu := hstrict (show d < d + δ by linarith) hupper
  rw [hc] at hl hu
  have hleft := (hfixed (d - δ)).eventually_lt ha hl
  have hright := ha.eventually_lt (hfixed (d + δ)) hu
  filter_upwards [hmono, hleft, hright] with C hm hlC huC
  have hlo : d - δ < s C := by
    by_contra! hn
    exact (not_lt_of_ge (hm hn)) hlC
  have hhi : s C < d + δ := by
    by_contra! hn
    exact (not_lt_of_ge (hm hn)) huC
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by change -ε < s C - d; linarith, by change s C - d < ε; linarith⟩

end
end NRRGProportionalCutoff
