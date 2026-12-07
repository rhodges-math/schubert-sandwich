import SchubertSandwich.Paper.InputWordData

/-! # Inverse entry lookup for the binary permutation record -/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming
open scoped BigOperators

/-- The bounded position of a value in a one-line permutation record. -/
def inverseEntry (word : Fin 3) (z : List Bool) (value : ℕ) : ℕ :=
  let n := inputDimension z
  min n (∑ i ∈ Finset.range n,
    if boundedTripleEntry n word.val i z = value then i else 0)

/-- A bounded inverse lookup is polynomial-time in unary. -/
theorem inverseEntry_unary (word : Fin 3) {Z : List Bool → List Bool} {V : List Bool → ℕ}
    (hZ : Z ∈ FP) (hV : UnaryFn V) : UnaryFn (fun z => inverseEntry word (Z z) (V z)) := by
  have hn := inputDimension_unary hZ
  have hentry := boundedTripleEntry_unary (mem_FP_comp pairFst_mem_FP hZ)
    (hn.comp pairFst_mem_FP) (UnaryFn.const word.val) UnaryFn.index
  have hselect := UnaryFn.ite (FPPred.eq hentry (hV.comp pairFst_mem_FP))
    UnaryFn.index (UnaryFn.const 0)
  refine (hn.min (hn.sum hselect)).of_eq fun z => ?_
  simp only [inverseEntry, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The raw inverse lookup gives exactly the inverse of a validated permutation. -/
theorem inverseEntry_eq (word : Fin 3) (z : List Bool) (h : ValidPermutationTriple z)
    (v : Fin (inputDimension z)) :
    inverseEntry word z v.val = ((inputPermutation word z h)⁻¹ v).val := by
  let n := inputDimension z
  let p := inputPermutation word z h
  have hv (j : Fin n) : boundedTripleEntry n word.val j.val z = (p j).val :=
    (parsedPermutation_apply n word.val z (validPermutationTriple_list z h word) j).symm
  have hs :
      (∑ j : Fin n, if boundedTripleEntry n word.val j.val z = v.val then j.val else 0) =
        (p⁻¹ v).val := by
    rw [Finset.sum_eq_single (p⁻¹ v)]
    · rw [hv, show p (p⁻¹ v) = v from p.apply_symm_apply v, ite_eq_left rfl]
    · intro j _ hj
      rw [hv, ite_eq_right]
      exact fun he => hj (p.injective ((Fin.ext he).trans (p.apply_symm_apply v).symm))
    · simp
  change min n (∑ j ∈ Finset.range n,
    if boundedTripleEntry n word.val j z = v.val then j else 0) = (p⁻¹ v).val
  rw [← Fin.sum_univ_eq_sum_range (fun j => if boundedTripleEntry n word.val j z = v.val
    then j else 0) n, hs, min_eq_right (p⁻¹ v).isLt.le]

end Sandwich
