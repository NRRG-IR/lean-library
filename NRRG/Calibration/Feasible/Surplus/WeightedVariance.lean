import NRRG.Calibration.Feasible.Surplus.BiasLimit

/-! Collection I — IV.11C.1: weighted refined bias–variance equilibrium. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

def feasibleFullWeightedRisk (C K : ℕ) (biasWeight s : ℝ) : ℝ :=
  feasibleFullResidualVariance C K s + biasWeight * feasibleFullResidualBias C K s ^ 2

def feasibleWeightedSurplusDegree (d biasWeight : ℝ) : ℝ :=
  feasibleCanonicalSurplusDegree (biasWeight*d)

theorem feasibleFullWeightedRisk_surplus_pairwise (d : ℕ) (biasWeight : ℝ) {s t : ℝ}
    (hs : s < 1 / 2) (ht : t < 1 / 2) :
    Tendsto (fun C : ℕ => 6*(C : ℝ)*
      (feasibleFullWeightedRisk C (C+d) biasWeight s -
          feasibleFullWeightedRisk C (C+d) biasWeight t))
      atTop (𝓝 (feasibleRealSurplusRisk (biasWeight*(d : ℝ)) s -
        feasibleRealSurplusRisk (biasWeight*(d : ℝ)) t)) := by
  have hv := feasibleFullResidualVariance_surplus_refined_fixed_pairwise d hs ht
  have hm := feasibleFullMSE_surplus_refined_pairwise d hs ht
  have h := hv.add ((tendsto_const_nhds (x := biasWeight)).mul (hm.sub hv))
  have he : feasibleRefinedRisk s - feasibleRefinedRisk t + biasWeight *
      (feasibleSurplusRefinedRisk d s - feasibleSurplusRefinedRisk d t -
        (feasibleRefinedRisk s - feasibleRefinedRisk t)) =
      feasibleRealSurplusRisk (biasWeight*(d : ℝ)) s -
          feasibleRealSurplusRisk (biasWeight*(d : ℝ)) t := by
    unfold feasibleSurplusRefinedRisk feasibleRealSurplusRisk
    ring
  rw [he] at h
  apply h.congr
  intro C
  unfold feasibleFullWeightedRisk feasibleFullResidualVariance
  ring

theorem feasibleWeightedSurplusDegree_spec {d biasWeight : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ biasWeight) :
    0 < feasibleWeightedSurplusDegree d biasWeight ∧ feasibleWeightedSurplusDegree d biasWeight <
        1/2 ∧
      feasibleSurplusBalance (biasWeight*d) (feasibleRefinedCoordinate
          (feasibleWeightedSurplusDegree d biasWeight)) = 0 :=
  feasibleCanonicalSurplusDegree_spec (mul_nonneg hw hd)

theorem feasibleWeightedSurplusDegree_strictMin {d biasWeight t : ℝ} (hd : 0 ≤ d) (hw : 0 ≤
    biasWeight)
    (ht : t < 1 / 2) (hne : t ≠ feasibleWeightedSurplusDegree d biasWeight) :
    feasibleRealSurplusRisk (biasWeight*d) (feasibleWeightedSurplusDegree d biasWeight) <
      feasibleRealSurplusRisk (biasWeight*d) t := by
  obtain ⟨h0,h1,he⟩ := feasibleWeightedSurplusDegree_spec hd hw
  exact feasibleRealSurplusDegree_strictMin (mul_nonneg hw hd) h0 h1 ht he hne

theorem feasibleWeightedSurplusDegree_zero (d : ℝ) :
    feasibleWeightedSurplusDegree d 0 = feasibleCanonicalSurplusDegree 0 := by
  simp [feasibleWeightedSurplusDegree]

theorem feasibleWeightedSurplusDegree_one (d : ℝ) :
    feasibleWeightedSurplusDegree d 1 = feasibleCanonicalSurplusDegree d := by
  simp [feasibleWeightedSurplusDegree]

theorem feasibleWeightedSurplusDegree_invariant {d e biasWeight μ : ℝ} (h : biasWeight * d = μ *
    e) :
    feasibleWeightedSurplusDegree d biasWeight = feasibleWeightedSurplusDegree e μ := by
  unfold feasibleWeightedSurplusDegree
  rw [h]

theorem feasibleWeightedSurplusDegree_strictMono {d biasWeight μ : ℝ} (hd : 0 < d)
    (hw : 0 ≤ biasWeight) (hwm : biasWeight < μ) :
    feasibleWeightedSurplusDegree d biasWeight < feasibleWeightedSurplusDegree d μ := by
  obtain ⟨h0,h1,he⟩ := feasibleWeightedSurplusDegree_spec hd.le hw
  obtain ⟨j0,j1,je⟩ := feasibleWeightedSurplusDegree_spec hd.le (show 0 ≤ μ by linarith)
  exact feasibleRealSurplusDegree_strictMono (mul_nonneg hw hd.le)
    (mul_lt_mul_of_pos_right hwm hd) h0 h1 j0 j1 he je

theorem feasibleFullWeightedRisk_surplus_eventually_strict (d : ℕ) {biasWeight t : ℝ}
    (hw : 0 ≤ biasWeight) (ht : t < 1 / 2) (hne : t ≠ feasibleWeightedSurplusDegree (d : ℝ)
        biasWeight) :
    ∀ᶠ C : ℕ in atTop,
      feasibleFullWeightedRisk C (C+d) biasWeight
          (feasibleWeightedSurplusDegree (d : ℝ) biasWeight) <
        feasibleFullWeightedRisk C (C+d) biasWeight t := by
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hs := (feasibleWeightedSurplusDegree_spec hd hw).2.1
  have hp := sub_pos.mpr (feasibleWeightedSurplusDegree_strictMin hd hw ht hne)
  have h := feasibleFullWeightedRisk_surplus_pairwise d biasWeight ht hs
  filter_upwards [h.eventually (lt_mem_nhds hp)] with C hC
  have hh : 0 < 6*(C : ℝ)*
      (feasibleFullWeightedRisk C (C+d) biasWeight t -
        feasibleFullWeightedRisk C (C+d) biasWeight
            (feasibleWeightedSurplusDegree (d : ℝ) biasWeight)) := hC
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 6*(C : ℝ))
    (sub_nonpos.mpr hn))) hh

end
end NRRGProportionalCutoff
