import NRRG.Calibration.Feasible.Inclusion.Law

/-! Collection I — Phase III.5F.3B.3B: unified feasible inclusion specialization. -/
namespace NRRGProportionalCutoff
open Filter
open scoped BigOperators Topology
noncomputable section

/-- Unified inclusion law, including totalized division outside feasible orders. -/
theorem feasibleInclusion_closed (C K j : ℕ) :
    feasibleInclusion C K j =
      (Nat.choose (min C K) j : ℝ) /
        (((j : ℝ) + 1) * Nat.choose K j) := by
  exact feasibleInclusion_binomial C K j

/-- Universal inclusion moments whenever the cutoff does not exceed capacity. -/
theorem feasibleInclusion_subcapacity (C K j : ℕ)
    (hKC : K ≤ C) (hj : j ≤ K) :
    feasibleInclusion C K j = 1 / ((j : ℝ) + 1) := by
  rw [feasibleInclusion_closed, min_eq_right hKC]
  have hk : (Nat.choose K j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hj))
  have hj' : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk, hj']

/-- Equal-capacity inclusion moments at every feasible order. -/
theorem feasibleInclusion_equalCapacity (C j : ℕ) (hj : j ≤ C) :
    feasibleInclusion C C j = 1 / ((j : ℝ) + 1) :=
  feasibleInclusion_subcapacity C C j le_rfl hj

/-- Supercapacity inclusion moments. -/
theorem feasibleInclusion_supercapacity (C K j : ℕ) (hCK : C ≤ K) :
    feasibleInclusion C K j =
      (Nat.choose C j : ℝ) / (((j : ℝ) + 1) * Nat.choose K j) := by
  rw [feasibleInclusion_closed, min_eq_left hCK]

/-- The three coefficients required by the exact antagonist risk. -/
theorem feasibleInclusion_equalCapacity_three (C : ℕ) (hC : 3 ≤ C) :
    feasibleInclusion C C 1 = 1/2 ∧
      feasibleInclusion C C 2 = 1/3 ∧
      feasibleInclusion C C 3 = 1/4 := by
  constructor
  · rw [feasibleInclusion_equalCapacity C 1 (by omega)]
    norm_num
  constructor
  · rw [feasibleInclusion_equalCapacity C 2 (by omega)]
    norm_num
  · rw [feasibleInclusion_equalCapacity C 3 hC]
    norm_num

/-- Eventual inclusion identities along the equal-capacity sequence. -/
theorem feasibleInclusion_equalCapacity_eventually :
    ∀ᶠ C : ℕ in atTop, feasibleInclusion C C 1 = 1/2 ∧
      feasibleInclusion C C 2 = 1/3 ∧
      feasibleInclusion C C 3 = 1/4 := by
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with C hC
  exact feasibleInclusion_equalCapacity_three C hC

end
end NRRGProportionalCutoff
