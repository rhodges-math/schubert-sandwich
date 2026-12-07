import SchubertSandwich.Paper.PieriInput
import SchubertSandwich.Paper.PermutationCodes

/-! # Encoding finite single-cycle Pieri triples

A positive-rank finite permutation triple has its prescribed external one-based code.
The typed single-cycle conditions pass to its decoded permutations by exact rank transport.
-/

noncomputable section

namespace Sandwich

open Encodings SchubertIntersections
open scoped Classical

/-- Encoding a finite restricted triple preserves all single-cycle Pieri input conditions. -/
theorem singleCyclePieriCode_permutationCode {n : ℕ} (hn : 0 < n)
    (f : Fin 3 → Equiv.Perm (Fin n))
    (hcycle : IsSingleCyclePieri (f 0) (f 1) (f 2)) :
    SingleCyclePieriCode
      (permutationCode n (List.ofFn fun i => (f 0 i).val + 1)
        (List.ofFn fun i => (f 1 i).val + 1) (List.ofFn fun i => (f 2 i).val + 1)) := by
  have hbound : ∀ value ∈ (List.ofFn fun i => (f 0 i).val + 1) ++
      (List.ofFn fun i => (f 1 i).val + 1) ++ (List.ofFn fun i => (f 2 i).val + 1),
      0 < value ∧ value ≤ n := by
    intro value hvalue
    simp only [List.mem_append, List.mem_ofFn] at hvalue
    rcases hvalue with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt (f 0 i).isLt⟩
    · exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt (f 1 i).isLt⟩
    · exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt (f 2 i).isLt⟩
  have hvalid := paperTripleValid_permutationCode n
    (List.ofFn fun i => (f 0 i).val + 1) (List.ofFn fun i => (f 1 i).val + 1)
    (List.ofFn fun i => (f 2 i).val + 1) hn List.length_ofFn List.length_ofFn
    List.length_ofFn hbound (by
      simp only [List.map_ofFn]
      exact validPermutationTriple_encodeTriple_ofFn f)
  refine ⟨hvalid, ?_⟩
  have htransport (m : ℕ) (hm : m = n) (u v w : Equiv.Perm (Fin m))
      (hu : HEq u (f 0)) (hv : HEq v (f 1)) (hw : HEq w (f 2)) :
      IsSingleCyclePieri u v w := by
    subst m
    rw [eq_of_heq hu, eq_of_heq hv, eq_of_heq hw]
    exact hcycle
  have hparse (z : List Bool)
      (hz : z = encodeTriple (List.ofFn fun i => (f 0 i).val)
        (List.ofFn fun i => (f 1 i).val) (List.ofFn fun i => (f 2 i).val))
      (hp : ValidPermutationTriple z) :
      IsSingleCyclePieri (inputPermutation 0 z hp) (inputPermutation 1 z hp)
        (inputPermutation 2 z hp) := by
    subst z
    apply htransport
    · rw [inputDimension, tripleListLength_encodeTriple _ _ _ (by decide : 0 < 3)]
      simp only [listOf_zero, List.length_ofFn]
    · exact inputPermutation_inputCode_ofFn_heq f 0 hp
    · exact inputPermutation_inputCode_ofFn_heq f 1 hp
    · exact inputPermutation_inputCode_ofFn_heq f 2 hp
  exact hparse _ (paperTripleToInternal_permutationCode hn f) _

end Sandwich
