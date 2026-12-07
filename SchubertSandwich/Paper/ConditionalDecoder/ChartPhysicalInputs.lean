import SchubertSandwich.Paper.ConditionalDecoder.ChartLeafTables
import SchubertSandwich.Paper.InputWordData

/-! # The prescribed permutation parser and brief semicircle fields of the chart compiler -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- This packet contains the input triple and the chart's sign and optional face fields. -/
def chartPacketRank (x : List Bool) : ℕ := inputDimension (pairFst x)

/-- Radial addresses are the first (n(n-1)) source coordinates. -/
def chartRadiusCount (x : List Bool) : ℕ := chartPacketRank x * (chartPacketRank x - 1)

/-- The face packet has a presence flag, endpoint flag, and address. -/
def chartPacketFace (x : List Bool) : List Bool := pairSnd (pairSnd x)

/-- The free dimension omits the sole fixed radial coordinate, when present. -/
def chartPacketFreeCount (x : List Bool) : ℕ :=
  let n := chartPacketRank x
  2 * (n * n) - if (chartPacketFace x)[0]?.getD false then 1 else 0

/-- The rank and the radial-coordinate bound can be computed in unary. -/
theorem chartPacketRank_unary : UnaryFn chartPacketRank := inputDimension_unary pairFst_mem_FP

/-- The known total word length of a balanced triple is a unary rank bound on every input. -/
theorem chartRadiusCount_unary : UnaryFn chartRadiusCount :=
  chartPacketRank_unary.mul (chartPacketRank_unary.sub (UnaryFn.const 1))

/-- Both chart flags have polynomial-time tests. -/
theorem chartPacketFace_mem_FP : chartPacketFace ∈ FP := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP

/-- Reading the face-presence flag changes the dimension by one. -/
theorem chartPacketFreeCount_unary : UnaryFn chartPacketFreeCount :=
  ((UnaryFn.const 2).mul (chartPacketRank_unary.mul chartPacketRank_unary)).sub
    (UnaryFn.ite (FPPred.getBit chartPacketFace_mem_FP (UnaryFn.const 0))
      (UnaryFn.const 1) (UnaryFn.const 0))

/-- The three words use consecutive angular and radial blocks. -/
def chartPacketWordOffset (word : Fin 3) (x : List Bool) : ℕ :=
  if word = 0 then 0
  else if word = 1 then inputWordLength 0 (pairFst x)
  else inputWordLength 0 (pairFst x) + inputWordLength 1 (pairFst x)

/-- Reading a word offset requires at most the preceding two inversion counts. -/
theorem chartPacketWordOffset_unary (word : Fin 3) : UnaryFn (chartPacketWordOffset word) := by
  unfold chartPacketWordOffset
  split
  · exact UnaryFn.const 0
  split
  · exact inputWordLength_unary 0 pairFst_mem_FP
  · exact (inputWordLength_unary 0 pairFst_mem_FP).add (inputWordLength_unary 1 pairFst_mem_FP)

/-- The raw angle template reads a single sign bit and the optional skipped coordinate. -/
def chartPacketAngle (x : List Bool) (i : ℕ) : List Bool × List Bool :=
  let face := chartPacketFace x
  let skip := if face[0]?.getD false then some (Nat.fromBitsLE (face.drop 2)) else none
  let negative := (pairFst (pairSnd x))[i]?.getD false
  chartAngularWords (chartPacketFreeCount x) skip i negative

/-- The partial chart radius uses the endpoint flag on the fixed face. -/
def chartPacketRadius (x : List Bool) (i : ℕ) : List Bool × List Bool :=
  let face := chartPacketFace x
  let skip := if face[0]?.getD false then some (Nat.fromBitsLE (face.drop 2), face[1]?.getD
    false) else none
  chartRadialWords (chartPacketFreeCount x) skip i

/-- Every local phase template reads its single bounded angular position. -/
theorem chartPacketAngle_mem_FP {X : List Bool → List Bool} {I : List Bool → ℕ}
    (hx : X ∈ FP) (hi : UnaryFn I) :
    ((fun x => (chartPacketAngle (X x) (I x)).1) ∈ FP) ∧
      ((fun x => (chartPacketAngle (X x) (I x)).2) ∈ FP) := by
  have hface := mem_FP_comp hx chartPacketFace_mem_FP
  have n := bits_mem_FP (chartPacketFreeCount_unary.comp hx)
  have address := drop_mem_FP hface (UnaryFn.const 2)
  have hsigns := mem_FP_comp (mem_FP_comp hx pairSnd_mem_FP) pairFst_mem_FP
  have hsign := FPPred.getBit hsigns hi
  have hfixed := FPPred.getBit hface (UnaryFn.const 0)
  simpa only [chartPacketAngle, Function.comp_apply, Nat.fromBitsLE_bits, Bool.decide_eq_true] using
    chartAngularWords_mem_FP n (bits_mem_FP hi) address hfixed hsign

/-- Every local radius extracts either a literal endpoint or a rational variable template. -/
theorem chartPacketRadius_mem_FP {X : List Bool → List Bool} {I : List Bool → ℕ}
    (hx : X ∈ FP) (hi : UnaryFn I) :
    ((fun x => (chartPacketRadius (X x) (I x)).1) ∈ FP) ∧
      ((fun x => (chartPacketRadius (X x) (I x)).2) ∈ FP) := by
  have hface := mem_FP_comp hx chartPacketFace_mem_FP
  have n := bits_mem_FP (chartPacketFreeCount_unary.comp hx)
  have address := drop_mem_FP hface (UnaryFn.const 2)
  have upper := FPPred.getBit hface (UnaryFn.const 1)
  have hfixed := FPPred.getBit hface (UnaryFn.const 0)
  simpa only [chartPacketRadius, Function.comp_apply, Nat.fromBitsLE_bits,
    Bool.decide_eq_true] using
    chartRadialWords_mem_FP n (bits_mem_FP hi) address hfixed upper

end Sandwich
