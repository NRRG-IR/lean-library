import NRRG.Calibration.Feasible.FixedDeficit.Recovery

/-! Collection I — Phase III.4E.4B.1: subsequential risk convergence.
Extend normalized powers from a strictly increasing capacity subsequence,
then reuse the full-sequence fixed-deficit risk theorem. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- Extend a sequence from an injective subsequence, using a constant elsewhere. -/
def fixedDeficitExtend (phi : ℕ → ℕ) (u : ℕ → ℝ) (tau : ℝ) (C : ℕ) : ℝ := by
  classical
  exact if h : ∃ n, phi n = C then u (Classical.choose h) else tau

theorem fixedDeficitExtend_apply {phi : ℕ → ℕ} (hphi : Function.Injective phi)
    (u : ℕ → ℝ) (tau : ℝ) (n : ℕ) :
    fixedDeficitExtend phi u tau (phi n) = u n := by
  unfold fixedDeficitExtend
  split
  · rename_i h
    rw [hphi (Classical.choose_spec h)]
  · rename_i h
    exact (h ⟨n, rfl⟩).elim

/-- The extension retains the limit along all natural capacities. -/
theorem fixedDeficitExtend_tendsto {phi : ℕ → ℕ} (hphi : StrictMono phi)
    {u : ℕ → ℝ} {tau : ℝ} (hu : Tendsto u atTop (𝓝 tau)) :
    Tendsto (fixedDeficitExtend phi u tau) atTop (𝓝 tau) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro eps heps
  obtain ⟨N, hN⟩ := hu eps heps
  refine ⟨phi N, ?_⟩
  intro C hC
  unfold fixedDeficitExtend
  split
  · rename_i h
    have hn : N ≤ Classical.choose h := by
      by_contra hn
      have hh := hphi (lt_of_not_ge hn)
      rw [Classical.choose_spec h] at hh
      exact (not_lt_of_ge hC) hh
    exact hN _ hn
  · rw [dist_self]
    exact heps

/-- The moving-degree risk limit also holds along arbitrary strictly increasing
capacity subsequences, with no assumption on the omitted capacities. -/
theorem fixedDeficitRisk_subsequence_tendsto {phi : ℕ → ℕ}
    (hphi : StrictMono phi) {s : ℕ → ℝ} {tau : ℝ} (htau : 0 < tau)
    (hu : Tendsto (fun n => -s (phi n) / (phi n : ℝ)) atTop (𝓝 tau))
    (d : ℕ) :
    Tendsto (fun n => feasibleFullMSE (phi n) (phi n - d) (s (phi n)))
      atTop (𝓝 (feasibleFixedDeficitRisk d tau)) := by
  let u : ℕ → ℝ := fun n => -s (phi n) / (phi n : ℝ)
  let v := fixedDeficitExtend phi u tau
  have hv : Tendsto v atTop (𝓝 tau) := fixedDeficitExtend_tendsto hphi hu
  have hp : Tendsto (fun C : ℕ => ((C : ℝ) * v C) / (C : ℝ))
      atTop (𝓝 tau) := by
    apply hv.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
    have hn : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
    change v C = (C : ℝ) * v C / (C : ℝ)
    field_simp
  have h := feasibleFixedDeficitRisk_tendsto htau hp d
  have htop : Tendsto phi atTop atTop := hphi.tendsto_atTop
  apply (h.comp htop).congr'
  filter_upwards [htop.eventually (eventually_ge_atTop (1 : ℕ))] with n hn
  have hc : (phi n : ℝ) ≠ 0 := by exact_mod_cast (show phi n ≠ 0 by omega)
  have he : v (phi n) = u n := fixedDeficitExtend_apply hphi.injective u tau n
  change feasibleFullMSE (phi n) (phi n - d) (-((phi n : ℝ) * v (phi n))) =
    feasibleFullMSE (phi n) (phi n - d) (s (phi n))
  rw [he]
  congr 1
  dsimp [u]
  field_simp

end
end NRRGProportionalCutoff
