import NRRG.Calibration.Feasible.Benchmark.Cutoff

/-! Collection I — Phase III.8: capacity-surplus reflection and aggregation. -/
namespace NRRGProportionalCutoff
open scoped BigOperators

noncomputable section

def feasibleBenchmarkSurplus {ι : Type*} (B : Finset ι) (C : ι → ℕ) (q : ι) : ℝ :=
  ((feasibleBenchmarkCutoff B C - C q : ℕ) : ℝ)

def feasibleBenchmarkMean {ι : Type*} (B : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ q ∈ B, f q) / (B.card : ℝ)

def feasibleBenchmarkMoment {ι : Type*} (B : Finset ι) (f : ι → ℝ) (k : ℕ) : ℝ :=
  feasibleBenchmarkMean B (fun q => (f q - feasibleBenchmarkMean B f)^k)

theorem feasibleBenchmarkSurplus_eq {ι : Type*} {B : Finset ι}
    {C : ι → ℕ} {q : ι} (hq : q ∈ B) :
    feasibleBenchmarkSurplus B C q = (feasibleBenchmarkCutoff B C : ℝ) - (C q : ℝ) := by
  unfold feasibleBenchmarkSurplus
  rw [Nat.cast_sub (feasibleBenchmarkCutoff_feasible hq)]

theorem feasibleBenchmarkSurplus_difference {ι : Type*} {B : Finset ι}
    {C : ι → ℕ} {p q : ι} (hp : p ∈ B) (hq : q ∈ B) :
    feasibleBenchmarkSurplus B C p - feasibleBenchmarkSurplus B C q =
      (C q : ℝ) - (C p : ℝ) := by
  rw [feasibleBenchmarkSurplus_eq hp, feasibleBenchmarkSurplus_eq hq]
  ring

theorem feasibleBenchmarkSurplus_distance {ι : Type*} {B : Finset ι}
    {C : ι → ℕ} {p q : ι} (hp : p ∈ B) (hq : q ∈ B) :
    |feasibleBenchmarkSurplus B C p - feasibleBenchmarkSurplus B C q| =
      |(C p : ℝ) - (C q : ℝ)| := by
  rw [feasibleBenchmarkSurplus_difference hp hq, abs_sub_comm]

theorem feasibleBenchmarkMean_reflection {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (a : ℝ) (f : ι → ℝ) :
    feasibleBenchmarkMean B (fun q => a - f q) = a - feasibleBenchmarkMean B f := by
  have hn : (B.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hB).ne'
  unfold feasibleBenchmarkMean
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem feasibleBenchmarkSurplus_mean {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (C : ι → ℕ) :
    feasibleBenchmarkMean B (feasibleBenchmarkSurplus B C) =
      (feasibleBenchmarkCutoff B C : ℝ) - feasibleBenchmarkMean B (fun q => (C q : ℝ)) := by
  calc
    _ = feasibleBenchmarkMean B (fun q => (feasibleBenchmarkCutoff B C : ℝ) - (C q : ℝ)) := by
      unfold feasibleBenchmarkMean
      congr 1
      exact Finset.sum_congr rfl (fun q hq => feasibleBenchmarkSurplus_eq hq)
    _ = _ := feasibleBenchmarkMean_reflection B hB _ _

theorem feasibleBenchmarkSurplus_centered {ι : Type*} {B : Finset ι}
    (hB : B.Nonempty) {C : ι → ℕ} {q : ι} (hq : q ∈ B) :
    feasibleBenchmarkSurplus B C q - feasibleBenchmarkMean B (feasibleBenchmarkSurplus B C) =
      -((C q : ℝ) - feasibleBenchmarkMean B (fun p => (C p : ℝ))) := by
  rw [feasibleBenchmarkSurplus_eq hq, feasibleBenchmarkSurplus_mean B hB C]
  ring

theorem feasibleBenchmarkSurplus_moment {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (C : ι → ℕ) (k : ℕ) :
    feasibleBenchmarkMoment B (feasibleBenchmarkSurplus B C) k =
      (-1 : ℝ)^k * feasibleBenchmarkMoment B (fun q => (C q : ℝ)) k := by
  unfold feasibleBenchmarkMoment
  -- Keep the means folded while reflecting each centered summand.
  change (∑ q ∈ B, (feasibleBenchmarkSurplus B C q - feasibleBenchmarkMean B
      (feasibleBenchmarkSurplus B C))^k) / (B.card : ℝ) =
    (-1 : ℝ)^k * ((∑ q ∈ B, ((C q : ℝ) - feasibleBenchmarkMean B
        (fun p => (C p : ℝ)))^k) / (B.card : ℝ))
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  rw [feasibleBenchmarkSurplus_centered hB hq]
  rw [← mul_pow]
  congr 1
  ring

theorem feasibleBenchmarkSurplus_variance {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (C : ι → ℕ) :
    feasibleBenchmarkMoment B (feasibleBenchmarkSurplus B C) 2 =
      feasibleBenchmarkMoment B (fun q => (C q : ℝ)) 2 := by
  rw [feasibleBenchmarkSurplus_moment B hB C 2]
  norm_num

end
end NRRGProportionalCutoff
