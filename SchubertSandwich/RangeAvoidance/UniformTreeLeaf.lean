import SchubertSandwich.RangeAvoidance.UniformTreePathCore
import SchubertSandwich.RangeAvoidance.TreePairs

/-!
# Polynomial-time prescribed tree leaves

The final address bit selects either half of the preceding paired m-bit address. Thus every
prescribed leaf label is a fixed-width block read, even on malformed or truncated addresses.
-/

namespace RangeAvoidance

open Complexity
open LinearProgramming

/-- The prescribed leaf is the addressed fixed-width half of its paired path prefix. -/
theorem pairTreeLeaf_bits (m : ℕ) (path : List Bool) :
    (pairTreeLeaf m path).val = blockOf m path (if path.getD (2 * m) false then 1 else 0) := by
  change (pairTreeLeaf m path).toList = _
  rw [pairTreeLeaf, List.Vector.toList_ofFn]
  apply List.ext_getElem
  · rw [List.length_ofFn, length_blockOf]
  · intro i hi hj
    have him : i < m := by simpa only [List.length_ofFn] using hi
    rw [List.getElem_ofFn, ← List.getD_eq_getElem _ false hj]
    simp only [List.getD_eq_getElem?_getD]
    rw [blockOf_getD path _ i him]
    cases hbit : (path[2 * m]?).getD false <;> simp_all

/-- Prescribed leaf labels at uniform widths and addresses are polynomial-time strings. -/
theorem pairTreeLeaf_mem_FP {width : List Bool → ℕ} {path : List Bool → List Bool}
    (hwidth : UnaryFn width) (hpath : path ∈ FP) :
    (fun z => (pairTreeLeaf (width z) (path z)).val) ∈ FP := by
  have hlast := FPPred.getBit hpath ((UnaryFn.const 2).mul hwidth)
  have hindex := UnaryFn.ite hlast (UnaryFn.const 1) (UnaryFn.const 0)
  apply mem_FP_of_eq (blockOf_mem_FP hwidth hpath hindex)
  intro z
  exact (pairTreeLeaf_bits (width z) (path z)).symm

end RangeAvoidance
