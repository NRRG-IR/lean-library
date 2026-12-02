import NRRG.Calibration.Feasible.Surplus.Duality

/-! Collection I — Phase III.7: minimal common strict-supercapacity cutoff. -/
namespace NRRGProportionalCutoff

/-- Maximum capacity over a finite benchmark, with zero for the empty benchmark. -/
def feasibleBenchmarkCapacity {ι : Type*} (B : Finset ι) (C : ι → ℕ) : ℕ :=
  B.sup C

/-- Minimal positive cutoff strictly exceeding all benchmark capacities. -/
def feasibleBenchmarkCutoff {ι : Type*} (B : Finset ι) (C : ι → ℕ) : ℕ :=
  feasibleBenchmarkCapacity B C + 1

theorem feasibleBenchmarkCapacity_le {ι : Type*} {B : Finset ι}
    {C : ι → ℕ} {q : ι} (hq : q ∈ B) :
    C q ≤ feasibleBenchmarkCapacity B C := by
  unfold feasibleBenchmarkCapacity
  exact Finset.le_sup hq

theorem feasibleBenchmarkCutoff_strict {ι : Type*} {B : Finset ι}
    {C : ι → ℕ} {q : ι} (hq : q ∈ B) :
    C q < feasibleBenchmarkCutoff B C := by
  have h := feasibleBenchmarkCapacity_le (C := C) hq
  unfold feasibleBenchmarkCutoff
  omega

theorem feasibleBenchmarkCutoff_feasible {ι : Type*} {B : Finset ι}
    {C : ι → ℕ} {q : ι} (hq : q ∈ B) :
    C q ≤ feasibleBenchmarkCutoff B C :=
  (feasibleBenchmarkCutoff_strict hq).le

theorem feasibleBenchmarkCutoff_le_iff {ι : Type*} (B : Finset ι)
    (C : ι → ℕ) (K : ℕ) :
    feasibleBenchmarkCutoff B C ≤ K ↔
      0 < K ∧ ∀ q ∈ B, C q < K := by
  constructor
  · intro h
    constructor
    · unfold feasibleBenchmarkCutoff at h
      omega
    · intro q hq
      exact lt_of_lt_of_le (feasibleBenchmarkCutoff_strict hq) h
  · rintro ⟨hK, h⟩
    have hs : feasibleBenchmarkCapacity B C ≤ K - 1 := by
      unfold feasibleBenchmarkCapacity
      apply Finset.sup_le
      intro q hq
      have hq' := h q hq
      omega
    unfold feasibleBenchmarkCutoff
    omega

theorem feasibleBenchmarkCutoff_isLeast {ι : Type*} (B : Finset ι)
    (C : ι → ℕ) :
    IsLeast {K : ℕ | 0 < K ∧ ∀ q ∈ B, C q < K}
      (feasibleBenchmarkCutoff B C) := by
  constructor
  · exact (feasibleBenchmarkCutoff_le_iff B C _).mp le_rfl
  · intro K hK
    exact (feasibleBenchmarkCutoff_le_iff B C K).mpr hK

theorem feasibleBenchmarkCutoff_surplus {ι : Type*} {B : Finset ι}
    {C : ι → ℕ} {q : ι} (hq : q ∈ B) :
    feasibleBenchmarkCutoff B C - C q =
      feasibleBenchmarkCapacity B C - C q + 1 := by
  have h := feasibleBenchmarkCapacity_le (C := C) hq
  unfold feasibleBenchmarkCutoff
  omega

theorem feasibleBenchmarkCutoff_surplus_eq_one_iff {ι : Type*} {B : Finset ι}
    {C : ι → ℕ} {q : ι} (hq : q ∈ B) :
    feasibleBenchmarkCutoff B C - C q = 1 ↔
      C q = feasibleBenchmarkCapacity B C := by
  have h := feasibleBenchmarkCapacity_le (C := C) hq
  rw [feasibleBenchmarkCutoff_surplus hq]
  omega

end NRRGProportionalCutoff
