import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.AddressPredicates

/-! # Convert a binary index to unary after truncating it at a short bound -/

namespace RelativizedClasses.DirectoryNat

open Complexity Encodings LinearProgramming

/-- A binary index clipped at a unary size has a polynomial-time unary representation. -/
theorem minUnary {n k : List Bool → ℕ} (hn : UnaryFn n) (hk : DirectoryNat k) :
    UnaryFn (fun x => Nat.min (n x) (k x)) := by
  let t := UnaryFn.index
  have hp := (ofUnary t).eq (hk.comp pairFst_mem_FP)
  have h : UnaryFn (fun x => firstIdx (fun j => j = k x) (n x)) := by
    apply UnaryFn.firstIdx_of_iff hn hp
    intro x j _
    simp only [pairFst_pair, pairSnd_pair, List.length_replicate]
  refine h.of_eq fun x => ?_
  let j := firstIdx (fun i => i = k x) (n x)
  have hj : j ≤ n x := firstIdx_le
  by_cases ht : j < n x
  · have hk' : j = k x := firstIdx_spec ht
    exact hk'.trans (min_eq_right (hk' ▸ hj)).symm
  · have hEq : j = n x := le_antisymm hj (Nat.le_of_not_gt ht)
    have hN : n x ≤ k x := by
      by_contra! hLt
      exact ht (firstIdx_lt_iff.mpr ⟨k x, hLt, rfl⟩)
    exact hEq.trans (min_eq_left hN).symm

end RelativizedClasses.DirectoryNat
