import Complexitylib.Classes.P.Iterate
import SchubertSandwich.LinearProgramming.Vectors.Blocks

/-! # Lists of arbitrary bitstrings

The unary list length is followed by the concatenation of delimited entries.
Empty entries occupy a delimiter, so their positions are preserved.
-/

namespace Encodings

open Complexity LinearProgramming

/-- The concatenation of the individually delimited bitstrings. -/
def bitstringListBody (entries : List (List Bool)) : List Bool :=
  entries.flatMap (fun bits => pair bits [])

/-- Encode the entry count and all delimited entries. -/
def bitstringListCode (entries : List (List Bool)) : List Bool :=
  pair (List.replicate entries.length true) (bitstringListBody entries)

/-- Read one entry by stripping the preceding delimiters. -/
def bitstringListAt (code : List Bool) (i : ℕ) : List Bool :=
  pairFst (pairSnd^[i] (pairSnd code))

/-- Any unary index selects a total list entry in polynomial time. -/
theorem bitstringListAt_mem_FP {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) : (fun z => bitstringListAt (Z z) (I z)) ∈ FP := by
  have hbody := mem_FP_comp hZ pairSnd_mem_FP
  have htail := iterate_mem_FP_of_step_le pairSnd_mem_FP hbody hI.mem_FP 0 (by
    intro z i _
    rw [Function.iterate_succ_apply', Nat.add_zero]
    exact pairSnd_length_le _)
  refine mem_FP_of_eq (mem_FP_comp htail pairFst_mem_FP) fun z => ?_
  simp only [Function.comp_apply, List.length_replicate, bitstringListAt]

end Encodings
