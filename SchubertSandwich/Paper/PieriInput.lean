import SchubertSandwich.Paper.RestrictedSchubert
import SchubertSandwich.FlagVarieties.TypeA.Permutations.ColumnPieri
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # Single-cycle Pieri inputs

The second permutation is a product of separated increasing adjacent pairs. The relative
target has one nontrivial cycle, whose length is one more than the inversion-length increase.
-/

noncomputable section

namespace Sandwich

open Encodings Schubert.FinPermutation

/-- The increasing adjacent pair at a zero-based starting position. -/
def pieriPairFactor {n : ℕ} (start : Fin (n - 2)) : Equiv.Perm (Fin n) :=
  columnPieriFactor ⟨start.val + 1, by have := start.isLt; omega⟩

/-- A product of increasing adjacent pairs whose starting positions are separated by three. -/
def IsSeparatedPieriProduct {n : ℕ} (v : Equiv.Perm (Fin n)) : Prop :=
  ∃ starts : List (Fin (n - 2)),
    starts.Pairwise (fun i j => i.val + 3 ≤ j.val ∨ j.val + 3 ≤ i.val) ∧
      v = (starts.map pieriPairFactor).prod

/-- A separated column product with a single relative cycle of the prescribed length. -/
def IsSingleCyclePieri {n : ℕ} (u v w : Equiv.Perm (Fin n)) : Prop :=
  IsSeparatedPieriProduct v ∧ (u⁻¹ * w).IsCycle ∧
    (u⁻¹ * w).support.card = length w - length u + 1

/-- A valid binary permutation triple satisfying the single-cycle Pieri conditions. -/
def SingleCyclePieriCode (code : List Bool) : Prop :=
  ∃ valid : PaperTripleValid code,
    let z := paperTripleToInternal code
    let h := validPermutationTriple_translation valid
    IsSingleCyclePieri
      (inputPermutation 0 z h) (inputPermutation 1 z h) (inputPermutation 2 z h)

/-- The column factors, separation and relative-cycle condition are the defining input tests. -/
theorem singleCyclePieriInput_iff {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    IsSingleCyclePieri u v w ↔
      (∃ starts : List (Fin (n - 2)),
        starts.Pairwise (fun i j => i.val + 3 ≤ j.val ∨ j.val + 3 ≤ i.val) ∧
          v = (starts.map pieriPairFactor).prod) ∧
        (u⁻¹ * w).IsCycle ∧ (u⁻¹ * w).support.card = length w - length u + 1 := Iff.rfl

end Sandwich
