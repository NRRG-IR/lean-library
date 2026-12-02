import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.WeightedGlobalBridge

/-!
# Explicit enumeration of canonical descending three-rank fibers

The six ordered interactions in a canonical fiber are precisely the
ordered pairs of distinct edges among (b,a), (c,a), and (c,b).
This is the finite enumeration needed for the local weighted evaluation.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Explicit six-element description of a canonical descending fiber. -/
theorem apThreeRankDescendingFiber_eq_six {K : ℕ}
    (a b c : Fin K) (hab : a < b) (hbc : b < c) :
    apThreeRankDescendingFiber a b c =
      {((b, a), (c, a)), ((c, a), (b, a)),
       ((b, a), (c, b)), ((c, b), (b, a)),
       ((c, a), (c, b)), ((c, b), (c, a))} := by
  classical
  ext t
  rcases t with ⟨p, q⟩
  constructor
  · intro ht
    obtain ⟨hp, hq, hpq⟩ :=
      (mem_apThreeRankDescendingFiber_iff a b c p q).mp ht
    rcases apThreeRank_edges_six_cases a b c p q hp hq hpq with
      h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl⟩ <;> simp
  · intro ht
    have hba : (b, a) ≠ (c, a) := by
      intro h
      have h' : b = c := congrArg Prod.fst h
      exact (ne_of_lt hbc) h'
    have hbc' : (b, a) ≠ (c, b) := by
      intro h
      have h' : b = c := congrArg Prod.fst h
      exact (ne_of_lt hbc) h'
    have hca : (c, a) ≠ (c, b) := by
      intro h
      have h' : a = b := congrArg Prod.snd h
      exact (ne_of_lt hab) h'
    have hcb : c ≠ b := ne_of_gt hbc
    have hba' : b ≠ a := ne_of_gt hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h | h | h | h | h <;> cases h <;>
      apply (mem_apThreeRankDescendingFiber_iff a b c _ _).mpr <;>
      simp [apThreeRankDescendingEdges, hba, hbc', hca, hcb, hba']

end
end NRRGProportionalCutoff
