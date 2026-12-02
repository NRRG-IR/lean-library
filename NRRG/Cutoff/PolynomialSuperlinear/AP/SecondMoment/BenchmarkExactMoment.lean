import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.BenchmarkBound
import NRRG.Cutoff.PolynomialSuperlinear.AP.Core.ExactMoment

/-!
# Exact unconditional AP second moment

The benchmark second moment is reduced to a finite sum over two ordered
rank pairs and the benchmark hit count. This retains the inclusion
probabilities needed for sharper estimates; unlike the harmonic upper
bound, no information is discarded.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Exact benchmark AP second moment, retaining the hit-count average. -/
theorem benchmarkAPSecondMoment_exact {C K : ℕ} (hCK : C ≤ K) :
    benchmarkAPSecondMoment C K =
      (∑ m : Fin (C + 1),
        ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
          ((m.val.choose (({p.1, p.2} : Finset (Fin K)) ∪
              {q.1, q.2}).card : ℝ) /
            (K.choose (({p.1, p.2} : Finset (Fin K)) ∪
              {q.1, q.2}).card : ℝ)) *
            (rankErrorWeight C (fun _ => 0) p *
              rankErrorWeight C (fun _ => 0) q)) /
        ((C : ℝ) + 1) := by
  unfold benchmarkAPSecondMoment
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  have hm : m.val ≤ K := le_trans (by omega : m.val ≤ C) hCK
  exact conditional_ap_second_moment_exact hm

end
end NRRGProportionalCutoff
