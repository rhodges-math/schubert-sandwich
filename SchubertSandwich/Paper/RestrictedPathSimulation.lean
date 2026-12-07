import SchubertSandwich.Paper.DescentProduct
import SchubertSandwich.Paper.RestrictedPathWords
import SchubertSandwich.LinearProgramming.Vectors.Loop

/-! # Polynomial-time simulation of crossing-chain witnesses -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming

/-- Apply in order the transpositions stored before the given cut. -/
def pathState (z witness : List Bool) (cuts : ℕ) : List Bool :=
  let n := inputDimension z
  loopN (fun cut state =>
    transposePathWords n (pathEndpoint n witness cut 0) (pathEndpoint n witness cut 1) state)
    cuts (pathInputWords z 0)

/-- The simulation uses a fixed-size polynomial-time vector loop. -/
theorem pathState_mem_FP {Z B : List Bool → List Bool} {K : List Bool → ℕ}
    (hZ : Z ∈ FP) (hB : B ∈ FP) (hK : UnaryFn K) :
    (fun x => pathState (Z x) (B x) (K x)) ∈ FP := by
  have hN := inputDimension_unary hZ
  have hrank := hN.comp ctx₂_mem_FP
  have hw := mem_FP_comp ctx₂_mem_FP hB
  have hp := pathEndpoint_unary hrank hw UnaryFn.index (UnaryFn.const 0)
  have hq := pathEndpoint_unary hrank hw UnaryFn.index (UnaryFn.const 1)
  have hs := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  exact loopN_mem_FP
    (step := fun x i s => transposePathWords (inputDimension (Z x))
      (pathEndpoint (inputDimension (Z x)) (B x) i 0)
      (pathEndpoint (inputDimension (Z x)) (B x) i 1) s)
    (transposePathWords_mem_FP hrank hp hq hs) (pathInputWords_mem_FP hZ (UnaryFn.const 0))
    hK (hN.mul hN) (fun x i s _ => length_transposePathWords _ _ _ _)
    (fun x => length_pathInputWords (Z x) 0)

/-- Inversion count of the current permutation words. -/
def pathInversionCount (n : ℕ) (state : List Bool) : ℕ :=
  naturalInversionCount n (pathWordValue n state)

/-- Comparing all pairs of bounded entries computes the inversion count in polynomial time. -/
theorem pathInversionCount_unary {N : List Bool → ℕ} {X : List Bool → List Bool}
    (hN : UnaryFn N) (hX : X ∈ FP) : UnaryFn (fun z => pathInversionCount (N z) (X z)) := by
  have hN' := hN.comp pairFst_mem_FP
  have hX' := mem_FP_comp pairFst_mem_FP hX
  have hrow := UnaryFn.index.div hN'
  have hcol := UnaryFn.index.mod hN'
  have htest := (FPPred.lt hrow hcol).and
    (FPPred.lt (pathWordValue_unary hN' hX' hcol) (pathWordValue_unary hN' hX' hrow))
  refine ((hN.mul hN).count htest).of_eq fun z => ?_
  simp only [pathInversionCount, naturalInversionCount, Function.comp_apply, pairFst_pair,
    pairSnd_pair, List.length_replicate]

end Sandwich
