import SchubertSandwich.Permanents.CircuitCookLevinLayer

/-! # Indexing equal-length gate blocks

Once all blocks have the same length, a quotient selects the block and a
remainder selects a gate in that block.
-/

namespace Permanents

open Complexity.SAT

/-- A block coordinate indexes a concatenation of equally sized lists. -/
theorem getElem?_flatten_uniform {α : Type*} (blocks : List (List α)) (width : ℕ)
    (h : ∀ block ∈ blocks, block.length = width)
    (blockIndex offset : ℕ) (hoffset : offset < width) :
    blocks.flatten[blockIndex * width + offset]? =
      (blocks[blockIndex]?).bind (fun block => block[offset]?) := by
  induction blocks generalizing blockIndex with
  | nil => simp
  | cons first rest ih =>
      have hfirst := h first (List.mem_cons_self ..)
      have hrest : ∀ block ∈ rest, block.length = width :=
        fun block hb => h block (List.mem_cons_of_mem _ hb)
      cases blockIndex with
      | zero =>
          have hleft : offset < first.length := by rwa [hfirst]
          simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add,
            List.getElem?_append_left hleft, List.getElem?_cons_zero, Option.bind_some]
      | succ j =>
          have hright : first.length ≤ j.succ * width + offset := by
            rw [hfirst, Nat.succ_mul]
            omega
          have hsub : j.succ * width + offset - first.length = j * width + offset := by
            rw [hfirst, Nat.succ_mul]
            omega
          rw [List.flatten_cons, List.getElem?_append_right hright, hsub,
            List.getElem?_cons_succ]
          exact ih hrest j

/-- A layer gate can be addressed by the signal and the offset within its formula. -/
theorem circuitLayer_gate (width stride : ℕ) (one zero : Lit) {count : ℕ}
    (terms : Fin count → List (List Lit))
    (hsize : ∀ i, ((terms i).map List.length).sum + (terms i).length + 1 = stride)
    (index : Fin count) (offset : ℕ) (hoffset : offset < stride) :
    (circuitLayer width stride one zero terms)[index.val * stride + offset]? =
      (circuitFormula (width + index.val * stride) one zero (terms index))[offset]? := by
  unfold circuitLayer
  rw [getElem?_flatten_uniform _ stride _ index.val offset hoffset]
  · have hi : index.val < (List.ofFn fun j : Fin count =>
        circuitFormula (width + j.val * stride) one zero (terms j)).length := by
      rw [List.length_ofFn]
      exact index.isLt
    simp only [List.getElem?_eq_getElem hi, List.getElem_ofFn, Option.bind_some]
  · intro block hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    rw [circuitFormula_length, hsize]

end Permanents
