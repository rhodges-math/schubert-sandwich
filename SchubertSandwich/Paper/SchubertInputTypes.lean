import SchubertSandwich.Paper.PieriInput

/-! # Schubert coefficients and the two restricted input types -/

noncomputable section

namespace Sandwich

open Encodings Schubert.FinPermutation

/-- Valid inputs return the generic coefficient in binary, with the specified Monk and Pieri
restrictions. The total function assigns zero to malformed strings. -/
theorem schubertInputs_spec :
    (∀ code (h : PaperTripleValid code),
      let z := paperTripleToInternal code
      let hz := validPermutationTriple_translation h
      (schubert code).bits = (SchubertIntersections.schubertCoefficient
        (inputPermutation 0 z hz) (inputPermutation 1 z hz) (inputPermutation 2 z hz)).bits) ∧
    (∀ code, ¬PaperTripleValid code → schubert code = 0) ∧
    (∀ {n : ℕ} (v : Equiv.Perm (Fin n)), IsNonadjacentSimpleProduct v ↔
      ∃ cuts : List (Fin (n - 1)), cuts.Pairwise (fun i j => i.val + 1 < j.val) ∧
        v = (cuts.map (fun i => adjacentTransposition (adjacentPositionOfIndex i))).prod) ∧
    (∀ {n : ℕ} (u v w : Equiv.Perm (Fin n)), IsSingleCyclePieri u v w ↔
      (∃ starts : List (Fin (n - 2)),
        starts.Pairwise (fun i j => i.val + 3 ≤ j.val ∨ j.val + 3 ≤ i.val) ∧
          v = (starts.map pieriPairFactor).prod) ∧
      (u⁻¹ * w).IsCycle ∧ (u⁻¹ * w).support.card = length w - length u + 1) := by
  exact ⟨schubertDefinition_spec.1, schubertDefinition_spec.2.1, fun _ => Iff.rfl,
    singleCyclePieriInput_iff⟩

end Sandwich
