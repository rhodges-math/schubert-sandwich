import SchubertSandwich.Permanents.WeightedGraph

/-! # Polynomial-time construction of binary edge graphs

Unary vertex coordinates identify an entry, stage and branch using quotient and
remainder. Reading one digit of the corresponding weight determines the remaining edges.
-/

namespace Permanents

open Complexity Encodings LinearProgramming

/-- Each graph adjacency bit is computable in polynomial time from natural vertex indices. -/
theorem weightedGraphBit_mem_FP {Z : List Bool → List Bool} {I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun z => [weightedGraphBit (Z z) (I z) (J z)]) ∈ FP := by
  have hn := weightedOrder_unary.comp hZ
  have hw := weightedWidth_unary.comp hZ
  have hr := hI.sub hn
  have hc := hJ.sub hn
  have hRE := hr.div ((UnaryFn.const 3).mul hw)
  have hCE := hc.div ((UnaryFn.const 3).mul hw)
  have hRS := (hr.div (UnaryFn.const 3)).mod hw
  have hCS := (hc.div (UnaryFn.const 3)).mod hw
  have hRP := hr.mod (UnaryFn.const 3)
  have hCP := hc.mod (UnaryFn.const 3)
  have hzero := UnaryFn.const 0
  have hnext := hRS.add (UnaryFn.const 1)
  have hOO := (FPPred.lt hzero hw).and
    (FPPred.of_flag (weightedBit_mem_FP hZ hI hJ hzero))
  have hOP := ((FPPred.eq (hCE.div hn) hI).and (FPPred.eq hCS hzero)).and
    (FPPred.lt hzero hCP)
  have hPO := (((FPPred.eq hRP hzero).and (FPPred.eq (hRE.mod hn) hJ)).and
    (FPPred.lt hnext hw)).and
      (FPPred.of_flag (weightedBit_mem_FP hZ (hRE.div hn) hJ hnext))
  have hbranch := ((FPPred.lt hzero hRP).and (FPPred.eq hCP hzero)).and
    (FPPred.eq hRS hCS)
  have hreturn := ((FPPred.eq hRP hzero).and (FPPred.lt hzero hCP)).and
    (FPPred.eq hCS hnext)
  have hPP := (FPPred.eq hI hJ).or ((FPPred.eq hRE hCE).and (hbranch.or hreturn))
  have hcode := FPPred.ite_mem_FP (FPPred.lt hI hn)
    (FPPred.ite_mem_FP (FPPred.lt hJ hn) hOO.flag_mem_FP hOP.flag_mem_FP)
    (FPPred.ite_mem_FP (FPPred.lt hJ hn) hPO.flag_mem_FP hPP.flag_mem_FP)
  refine mem_FP_of_eq hcode fun z => ?_
  dsimp only [weightedGraphBit]
  split_ifs <;> simp [and_assoc, Bool.and_assoc]

/-- Write the binary edge graph as a canonical zero-one matrix code. -/
def weightedToZeroOne (code : List Bool) : List Bool := matrixCode (weightedGraphMatrix code)

/-- The complete binary-weight replacement is a deterministic polynomial-time program. -/
theorem weightedToZeroOne_mem_FP : weightedToZeroOne ∈ FP := by
  have hk := weightedGraphOrder_unary
  have hbase := weightedGraphBit_mem_FP pairFst_mem_FP
    (UnaryFn.index.div (hk.comp pairFst_mem_FP))
    (UnaryFn.index.mod (hk.comp pairFst_mem_FP))
  have hbits := bitwise_mem_FP (len := fun z => weightedGraphOrder z * weightedGraphOrder z)
    (b := fun z q => weightedGraphBit z (q / weightedGraphOrder z) (q % weightedGraphOrder z))
    (hk.mul hk) hbase (by
    intro z i
    simp only [pairFst_pair, pairSnd_pair, List.length_replicate])
  refine mem_FP_of_eq (packMatrixBits_mem_FP hk hbits) fun z => ?_
  dsimp only [weightedToZeroOne, matrixCode, weightedGraphMatrix]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, List.length_range]
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rfl

end Permanents
