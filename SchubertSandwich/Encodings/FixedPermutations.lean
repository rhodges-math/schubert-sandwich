import SchubertSandwich.Encodings.FixedFieldFP
import SchubertSandwich.Encodings.NaturalBits
import SchubertSandwich.Encodings.PermutationCodeWrite

/-! # Fixed-width one-line permutation triples

Each of the three one-line permutations uses one-based entries in fields of width
the ceiling binary logarithm of the rank plus one. Oversized entries remain invalid
after saturation at the first out-of-range value.
-/

namespace Encodings

open Complexity LinearProgramming

/-- A one-based permutation entry, saturated at the first value above the declared rank. -/
def fixedPermutationEntry (rank : ℕ) (code : List Bool) (component index : ℕ) : ℕ :=
  min (fixedFieldValue (Nat.clog 2 (rank + 1)) code (component * rank + index)) (rank + 1)

/-- The external rank-prefixed permutation code read from three fixed-width lists. -/
def fixedPermutationCode (rank : ℕ) (code : List Bool) : List Bool :=
  permutationCode rank
    ((List.range rank).map (fixedPermutationEntry rank code 0))
    ((List.range rank).map (fixedPermutationEntry rank code 1))
    ((List.range rank).map (fixedPermutationEntry rank code 2))

private def fixedPermutationField {n : ℕ} (permutations : Fin 3 → Equiv.Perm (Fin n))
    (position : Fin (3 * n)) : Fin (2 ^ Nat.clog 2 (n + 1)) :=
  let coordinate : Fin 3 × Fin n := finProdFinEquiv.symm position
  ⟨(permutations coordinate.1 coordinate.2).val + 1,
    (Nat.succ_lt_succ (permutations coordinate.1 coordinate.2).isLt).trans_le
      (Nat.le_pow_clog (by decide) (n + 1))⟩

/-- The row-major fixed-width bits of three one-based permutations. -/
def fixedPermutationBits {n : ℕ} (permutations : Fin 3 → Equiv.Perm (Fin n)) : List Bool :=
  fixedFieldsBits (Nat.clog 2 (n + 1)) (3 * n) (fixedPermutationField permutations)

/-- The one-line fields use exactly three rank-length blocks of the declared bit width. -/
theorem length_fixedPermutationBits {n : ℕ} (permutations : Fin 3 → Equiv.Perm (Fin n)) :
    (fixedPermutationBits permutations).length = 3 * n * Nat.clog 2 (n + 1) :=
  length_fixedFieldsBits _ _ _

/-- A permutation field is read exactly, independently of all following description fields. -/
theorem fixedPermutationEntry_bits {n : ℕ} (permutations : Fin 3 → Equiv.Perm (Fin n))
    (component : Fin 3) (index : Fin n) (suffix : List Bool) :
    fixedPermutationEntry n (fixedPermutationBits permutations ++ suffix)
      component.val index.val = (permutations component index).val + 1 := by
  let position : Fin (3 * n) := finProdFinEquiv (component, index)
  have hfields := (fixedFields_append (Nat.clog 2 (n + 1)) (3 * n)
    (fixedPermutationBits permutations) suffix (length_fixedPermutationBits permutations)).trans
      (fixedFields_fixedFieldsBits _ _ (fixedPermutationField permutations))
  have hraw := congrArg (fun fields => (fields position).val) hfields
  change fixedFieldValue (Nat.clog 2 (n + 1))
    (fixedPermutationBits permutations ++ suffix) position.val =
      (fixedPermutationField permutations position).val at hraw
  unfold fixedPermutationEntry
  rw [show component.val * n + index.val = position.val by
    change component.val * n + index.val = index.val + n * component.val
    ring, hraw]
  simp only [position, fixedPermutationField, Equiv.symm_apply_apply]
  exact min_eq_left (Nat.succ_le_succ (Nat.le_of_lt (permutations component index).isLt))

/-- Three fixed-width one-line permutations recover their rank-prefixed external code. -/
theorem fixedPermutationCode_bits {n : ℕ} (permutations : Fin 3 → Equiv.Perm (Fin n))
    (suffix : List Bool) :
    fixedPermutationCode n (fixedPermutationBits permutations ++ suffix) =
      permutationCode n (List.ofFn fun i => (permutations 0 i).val + 1)
        (List.ofFn fun i => (permutations 1 i).val + 1)
        (List.ofFn fun i => (permutations 2 i).val + 1) := by
  have hlist (component : Fin 3) :
      (List.range n).map (fixedPermutationEntry n
        (fixedPermutationBits permutations ++ suffix) component.val) =
          List.ofFn (fun i => (permutations component i).val + 1) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_ofFn]
    · intro i hi _
      have hi' : i < n := by simpa only [List.length_map, List.length_range] using hi
      simpa only [List.getElem_map, List.getElem_range, List.getElem_ofFn] using
        fixedPermutationEntry_bits permutations component ⟨i, hi'⟩ suffix
  unfold fixedPermutationCode
  have hzero := hlist 0
  have hone := hlist 1
  have htwo := hlist 2
  change (List.range n).map (fixedPermutationEntry n
    (fixedPermutationBits permutations ++ suffix) 0) =
      List.ofFn (fun i => (permutations 0 i).val + 1) at hzero
  change (List.range n).map (fixedPermutationEntry n
    (fixedPermutationBits permutations ++ suffix) 1) =
      List.ofFn (fun i => (permutations 1 i).val + 1) at hone
  change (List.range n).map (fixedPermutationEntry n
    (fixedPermutationBits permutations ++ suffix) 2) =
      List.ofFn (fun i => (permutations 2 i).val + 1) at htwo
  rw [hzero, hone, htwo]

/-- Reading any saturated permutation field is polynomial-time in unary. -/
theorem fixedPermutationEntry_unary {N B I : List Bool → ℕ} {C : List Bool → List Bool}
    (hN : UnaryFn N) (hC : C ∈ FP) (hB : UnaryFn B) (hI : UnaryFn I) :
    UnaryFn fun z => fixedPermutationEntry (N z) (C z) (B z) (I z) := by
  have hw := natClogTwo_unary (hN.add (UnaryFn.const 1))
  have hf := blockOf_mem_FP hw hC ((hB.mul hN).add hI)
  simpa only [fixedPermutationEntry, fixedFieldValue,
    LinearProgramming.binValLE_eq_fromBitsLE] using
    UnaryFn.fromBitsLE_min hf (hN.add (UnaryFn.const 1))

/-- A fixed-width triple is converted to the external permutation format in polynomial time. -/
theorem fixedPermutationCode_mem_FP {N : List Bool → ℕ} {C : List Bool → List Bool}
    (hN : UnaryFn N) (hC : C ∈ FP) :
    (fun z => fixedPermutationCode (N z) (C z)) ∈ FP := by
  exact permutationCode_mem_FP hN
    (fixedPermutationEntry_unary (hN.comp pairFst_mem_FP)
      (mem_FP_comp pairFst_mem_FP hC) (UnaryFn.const 0) UnaryFn.index)
    (fixedPermutationEntry_unary (hN.comp pairFst_mem_FP)
      (mem_FP_comp pairFst_mem_FP hC) (UnaryFn.const 1) UnaryFn.index)
    (fixedPermutationEntry_unary (hN.comp pairFst_mem_FP)
      (mem_FP_comp pairFst_mem_FP hC) (UnaryFn.const 2) UnaryFn.index)

end Encodings
