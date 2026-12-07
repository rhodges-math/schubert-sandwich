import SchubertSandwich.Permanents.MatrixCNFNormalize
import Mathlib.SetTheory.Cardinal.Finite

/-! # Clause truth and finite-domain satisfying assignments -/

namespace Permanents

open Complexity.SAT

/-- Count assignments that satisfy one literal of each clause and specify width three. -/
theorem threeCNFDefinitions_spec :
    (∀ (N : ℕ) (formula : CNF), countCNF N formula =
      Nat.card {bits : Fin N → Bool // ∀ clause ∈ formula, ∃ lit ∈ clause,
        Assignment.get (List.ofFn bits) lit.var = lit.sign}) ∧
    ∀ formula : CNF, CNFThree formula ↔ ∀ clause ∈ formula, (clause : Clause).length ≤ 3 := by
  refine ⟨fun N formula => ?_, fun _ => Iff.rfl⟩
  rw [countCNF, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun bits => ?_
  simp [CNF.eval, Clause.eval, List.all_eq_true, List.any_eq_true, Lit.eval]

end Permanents
