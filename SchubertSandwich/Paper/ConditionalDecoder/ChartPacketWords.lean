import SchubertSandwich.Paper.ConditionalDecoder.ChartPhysicalInputs
import SchubertSandwich.Paper.ConditionalDecoder.ChartIdentityWord
import SchubertSandwich.Paper.ConditionalDecoder.ChartWordRun

/-! # Compile the three canonical incidence words from the input triple -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- A factor uses its canonical sorting label and the two radius/angle occurrence addresses. -/
def chartPacketFactor (word : Fin 3) (x : List Bool) (i : ℕ) : List Bool :=
  let k := chartPacketWordOffset word x + i
  chartDiskTable (chartPacketRank x) (chartPacketFreeCount x) (inputWordLabel word i (pairFst x))
    (chartPacketRadius x k) (chartPacketAngle x (chartRadiusCount x + k))

/-- Local word labels and their matrix programs are generated directly by the validated parser. -/
theorem chartPacketFactor_mem_FP (word : Fin 3) {X : List Bool → List Bool} {I : List Bool → ℕ}
    (hx : X ∈ FP) (hi : UnaryFn I) :
    (fun x => chartPacketFactor word (X x) (I x)) ∈ FP := by
  have z := mem_FP_comp hx pairFst_mem_FP
  have k := ((chartPacketWordOffset_unary word).comp hx).add hi
  have angle := (chartRadiusCount_unary.comp hx).add k
  obtain ⟨ra, ru⟩ := chartPacketRadius_mem_FP hx k
  obtain ⟨ac, ae⟩ := chartPacketAngle_mem_FP hx angle
  exact chartDiskTable_mem_FP (chartPacketRank_unary.comp hx)
    (chartPacketFreeCount_unary.comp hx) (inputWordLabel_unary word z hi) ra ru ac ae

/-- The absolute phase block after the radial and disk-angle addresses. -/
def chartPacketTerminalPhase (second : Bool) (x : List Bool) (i : ℕ) : List Bool × List Bool :=
  let n := chartPacketRank x
  let off := 2 * chartRadiusCount x + if second then n else 0
  chartPacketAngle x (off + i)

/-- The two diagonal terminal programs are computed with constant-size rational templates. -/
theorem chartPacketTerminalPhase_mem_FP (second : Bool) :
    (fun x => chartDiagonalTable (chartPacketRank x) (chartPacketFreeCount x)
      (chartPacketTerminalPhase second x)) ∈ FP := by
  apply chartDiagonalTable_mem_FP chartPacketRank_unary chartPacketFreeCount_unary
  intro I hi b
  have rank := chartPacketRank_unary.comp pairFst_mem_FP
  have radial := ((UnaryFn.const 2).mul chartRadiusCount_unary).comp pairFst_mem_FP
  have off : UnaryFn (fun x => if second then chartPacketRank (pairFst x) else 0) := by
    cases second
    · exact UnaryFn.const 0
    · exact rank
  obtain ⟨re, im⟩ := chartPacketAngle_mem_FP pairFst_mem_FP ((radial.add off).add hi)
  cases b
  · exact re
  · exact im

/-- The tested rank bound keeps every accumulated suffix of the reverse word within polynomial
width. -/
def chartPacketWord (word : Fin 3) (x : List Bool) : List Bool :=
  let n := chartPacketRank x
  let free := chartPacketFreeCount x
  let count := inputWordLength word (pairFst x)
  let factors := chartExpressionTable count (chartPacketFactor word x)
  chartWordRun n free count (chartIdentityWord n free) factors

/-- A complete incidence word is written in polynomial time, including the factor list and its
fold. -/
theorem chartPacketWord_mem_FP (word : Fin 3) : chartPacketWord word ∈ FP := by
  have count := inputWordLength_unary word pairFst_mem_FP
  have base := chartIdentityWord_mem_FP chartPacketRank_unary chartPacketFreeCount_unary
  have factors := chartExpressionTable_mem_FP count
    (chartPacketFactor_mem_FP word pairFst_mem_FP (UnaryFn.length pairSnd_mem_FP))
  exact chartWordRun_mem_FP chartPacketRank_unary chartPacketFreeCount_unary count base factors

end Sandwich
