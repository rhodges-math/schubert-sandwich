import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabSyntaxWorker
import SchubertSandwich.Paper.ConditionalDecoder.OrderedSlabResolver

/-! # Read a single literal of the computed indexed slab-elimination input -/

noncomputable section

namespace Sandwich

open Complexity PolynomialSystems

/-- The coefficient payload stores its atom before its slot and bit pair. -/
def targetSlabCoefficientPacket (x : List Bool) : List Bool :=
  let context := pairFst (pairFst x)
  let fields := pairSnd x
  pair (pair context (pairSnd fields)) (pairFst fields)

/-- Repacking the callback fields uses only the fixed delimiters. -/
theorem targetSlabCoefficientPacket_mem_FP : targetSlabCoefficientPacket ∈ FP :=
  mem_FP_pair (mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP)) (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)

end Sandwich
