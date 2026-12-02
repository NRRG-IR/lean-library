import NRRG.Calibration.Feasible.Risk.ProxyLimits

/-! Phase II.4C: transfer of proxy-risk limits via a vanishing error bound.
The finite feasible-law bound is an explicit hypothesis until its source
lemma can be connected to this module. -/
open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- A vanishing absolute proxy error transfers any moving-degree limit. -/
theorem feasibleFullMSE_tendsto_of_proxy_error
    {K : ℕ → ℕ} {s e : ℕ → ℝ} {L : ℝ}
    (hp : Tendsto (fun C => feasibleFullProxyMSE C (K C) (s C))
      atTop (𝓝 L))
    (he : Tendsto e atTop (𝓝 0))
    (hbound : ∀ᶠ C in atTop,
      |feasibleFullMSE C (K C) (s C) -
        feasibleFullProxyMSE C (K C) (s C)| ≤ e C) :
    Tendsto (fun C => feasibleFullMSE C (K C) (s C))
      atTop (𝓝 L) := by
  have hlo : ∀ᶠ C in atTop,
      feasibleFullProxyMSE C (K C) (s C) - e C ≤
        feasibleFullMSE C (K C) (s C) := by
    filter_upwards [hbound] with C hC
    have h := (abs_le.mp hC).1
    linarith
  have hhi : ∀ᶠ C in atTop,
      feasibleFullMSE C (K C) (s C) ≤
        feasibleFullProxyMSE C (K C) (s C) + e C := by
    filter_upwards [hbound] with C hC
    have h := (abs_le.mp hC).2
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hp.sub he)
    (by simpa only [add_zero] using hp.add he) hlo hhi

/-- Fixed-degree proportional transfer, conditional on the finite error bound. -/
theorem feasibleFullMSE_fixed_limit_of_proxy_error
    {K : ℕ → ℕ} {κ s : ℝ} {e : ℕ → ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (he : Tendsto e atTop (𝓝 0))
    (hbound : ∀ᶠ C in atTop,
      |feasibleFullMSE C (K C) s - feasibleFullProxyMSE C (K C) s| ≤ e C) :
    Tendsto (fun C => feasibleFullMSE C (K C) s) atTop
      (𝓝 (feasibleSubcapacityRisk κ s)) := by
  exact feasibleFullMSE_tendsto_of_proxy_error
    (s := fun _ => s) (feasibleFullProxyMSE_fixed_limit hκ hκ1 hr) he hbound

end
end NRRGProportionalCutoff
