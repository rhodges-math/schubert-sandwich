import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabBasicBranches

/-! # The off-pivot clause has one exceptional coefficient given by earlier records -/

noncomputable section

namespace Sandwich

attribute [local irreducible] chartPacketDifferential targetMachineChartSource

open Complexity Encodings RelativizedClasses

/-- Read the bounded coordinate of the off-pivot equation. -/
def branchCoordinate (x : List Bool) : ℕ :=
  targetSlabUnaryAddress (targetSlabBranchDimension x) (pairSnd x)

private theorem branchCoordinate_unary : UnaryFn branchCoordinate :=
  targetSlabUnaryAddress_unary targetSlabBranchDimension_unary pairSnd_mem_FP

/-- Take the computed pivot field carried by the coefficient request. -/
def branchPivot (x : List Bool) : ℕ :=
  targetSlabUnaryAddress (targetSlabBranchDimension x) (targetSlabPivotWord (pairFst x))

private theorem branchPivot_unary : UnaryFn branchPivot :=
  targetSlabUnaryAddress_unary targetSlabBranchDimension_unary (mem_FP_comp (f := pairFst) (g :=
    targetSlabPivotWord) pairFst_mem_FP targetSlabPivotWord_mem_FP)

/-- Read a variable coefficient independently of the preceding digit prefix. -/
def offPivotStaticReply (degree : ℕ) (x : List Bool) : List Bool :=
  let i := branchCoordinate x
  let f := targetSlabBranchFree x
  let d := targetSlabBranchDimension x
  let source := targetSlabBranchSource x
  let s := Nat.fromBitsLE (targetSlabStartWord (pairFst x))
  let code := slabOffPivotWord (Nat.fromBitsLE (targetSlabSlotWord (pairFst x)))
    (3 ^ (f + (d + d) + targetMachineOutputGate source i)) (3 ^ (f + (d + i)))
    (targetSlabShiftAt degree source 0) (targetSlabShiftAt degree source ((i + 1) * s))
  staticSlabCoefficientReply code (targetSlabBitWord (pairFst x))

private theorem offPivotStaticReply_mem_FP (degree : ℕ) : offPivotStaticReply degree ∈ FP := by
  have output := targetMachineOutputGate_unary targetSlabBranchSource_mem_FP branchCoordinate_unary
  have start := mem_FP_comp (f := pairFst) (g := targetSlabStartWord) pairFst_mem_FP
    targetSlabStartWord_mem_FP
  have one := bits_mem_FP (branchCoordinate_unary.add (UnaryFn.const 1))
  have exp := binaryAddressMul_mem_FP one start
  have width := targetSlabShiftAt_bits_mem_FP degree targetSlabBranchSource_mem_FP exp
  have full := targetSlabShiftAt_bits_mem_FP degree targetSlabBranchSource_mem_FP
    (constFn_mem_FP [])
  have coeff := slabOffPivotBranch_mem_FP targetSlabBranchFree_unary targetSlabBranchDimension_unary
    output branchCoordinate_unary targetSlabBranchSlot_mem_FP full width
  have out := staticSlabCoefficientReply_mem_FP coeff targetSlabBranchBit_mem_FP
  unfold offPivotStaticReply
  simpa only [Function.comp_apply, Nat.fromBitsLE_bits, show Nat.fromBitsLE [] = 0 from rfl]
    using out

/-- The single constant coefficient reads computed predecessor frames. -/
def offPivotPrefixReply (degree : ℕ) (sign digit : List Bool → List Bool) (x : List Bool)
    : List Bool :=
  let d := targetSlabBranchDimension x
  let source := targetSlabBranchSource x
  let L := Nat.fromBitsLE (targetMachineLengthWord source)
  let b := targetMachineRadixExponent degree source
  let s := Nat.fromBitsLE (targetSlabStartWord (pairFst x))
  let i := branchCoordinate x + 1
  let bit := Nat.fromBitsLE (targetSlabBitWord (pairFst x))
  prefixLiteralResponse b d L i s bit (targetSlabShiftAt degree source (d * L))
    (sign (pairFst (pairFst x))) (fun j => digit (pair (pairFst (pairFst x)) j.bits))

private theorem offPivotPrefixReply_mem_FP (degree : ℕ) {Sign Digit : List Bool → List Bool}
    (hsign : Sign ∈ FP) (hdigit : Digit ∈ FP) : offPivotPrefixReply degree Sign Digit ∈ FP := by
  have i := bits_mem_FP (branchCoordinate_unary.add (UnaryFn.const 1))
  have dim := bits_mem_FP targetSlabBranchDimension_unary
  have L := mem_FP_comp targetSlabBranchSource_mem_FP targetMachineLengthWord_mem_FP
  have start := mem_FP_comp (f := pairFst) (g := targetSlabStartWord) pairFst_mem_FP
    targetSlabStartWord_mem_FP
  have base := bits_mem_FP ((targetMachineRadixExponent_unary degree).comp
    targetSlabBranchSource_mem_FP)
  have exp := binaryAddressMul_mem_FP dim L
  have shift := targetSlabShiftAt_bits_mem_FP degree targetSlabBranchSource_mem_FP exp
  have metadata := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have sign := mem_FP_comp metadata hsign
  have repack := mem_FP_pair (mem_FP_comp pairFst_mem_FP metadata) pairSnd_mem_FP
  have digit := mem_FP_comp repack hdigit
  have out := prefixLiteralResponse_mem_FP base dim L i start targetSlabBranchBit_mem_FP
    shift sign digit
  unfold offPivotPrefixReply
  simpa only [Function.comp_apply, Nat.fromBitsLE_bits, pairFst_pair, pairSnd_pair] using out

/-- The pivot's vacuous equation is zero; each other constant uses the prescribed prefix. -/
def targetSlabOffPivotBranch (degree : ℕ) (sign digit : List Bool → List Bool) (x : List Bool)
    : List Bool :=
  if branchCoordinate x = branchPivot x then [false, false]
  else if Nat.fromBitsLE (targetSlabSlotWord (pairFst x)) = 0 then offPivotPrefixReply degree
    sign digit x
  else offPivotStaticReply degree x

/-- All dispatch is polynomial-time per step, and recursive requests are emitted as short child
frames. -/
theorem targetSlabOffPivotBranch_mem_FP (degree : ℕ) {Sign Digit : List Bool → List Bool}
    (hsign : Sign ∈ FP) (hdigit : Digit ∈ FP) : targetSlabOffPivotBranch degree Sign Digit
      ∈ FP := by
  have pivot := FPPred.eq branchCoordinate_unary branchPivot_unary
  have slot := (binaryAddressLt_fpPred (constFn_mem_FP []) targetSlabBranchSlot_mem_FP).not.of_iff
    (q := fun x => Nat.fromBitsLE (targetSlabSlotWord (pairFst x)) = 0)
    (fun _ => by simp only [show Nat.fromBitsLE [] = 0 from rfl, Nat.not_lt, Nat.le_zero])
  exact FPPred.ite_mem_FP pivot (constFn_mem_FP [false, false])
    (FPPred.ite_mem_FP slot (offPivotPrefixReply_mem_FP degree hsign hdigit)
      (offPivotStaticReply_mem_FP degree))

end Sandwich
