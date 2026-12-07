import SchubertSandwich.Paper.ConditionalEndpointStaticCoordinates
import SchubertSandwich.Paper.ConditionalEndpointStaticPolynomials
import SchubertSandwich.Paper.ConditionalEndpointGateRead
import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabAtomWorker
import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabReadback

/-! # Uniform dispatch on the table-independent coefficients of the endpoint formula -/

noncomputable section

namespace Sandwich

open Complexity RelativizedClasses MvPolynomial PolynomialSystems

attribute [local irreducible] targetSlabGates targetSlabChart targetMachineChartSource
  targetSlabBitWord targetSlabSlotWord targetSlabSource targetMachineDerivativeGate
    targetSlabBranchFree

private def endpointMaximumBranch (x : List Bool) : List Bool :=
  let fields := pairSnd x
  let i := targetSlabUnaryAddress (targetSlabBranchDimension x) (fields.drop 1)
  let slot := Nat.fromBitsLE (targetSlabSlotWord (pairFst x))
  staticSlabCoefficientReply (slabMaximumWord slot (3 ^ (targetSlabBranchFree x + i)) 0
    (fields[0]?.getD false)) (targetSlabBitWord (pairFst x))

private theorem endpointMaximumBranch_mem_FP : endpointMaximumBranch ∈ FP := by
  have i := targetSlabUnaryAddress_unary targetSlabBranchDimension_unary
    (drop_mem_FP pairSnd_mem_FP (.const 1))
  have sign := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)
  have coeff := slabMaximumBranch_mem_FP targetSlabBranchFree_unary i targetSlabBranchSlot_mem_FP
    (constFn_mem_FP []) sign
  have run := staticSlabCoefficientReply_mem_FP coeff targetSlabBranchBit_mem_FP
  unfold endpointMaximumBranch
  simpa only [Function.comp_apply, show Nat.fromBitsLE [] = 0 from rfl,
    Bool.decide_eq_true] using run

private def endpointBoxBranch (x : List Bool) : List Bool :=
  let fields := pairSnd x
  let chart := targetSlabChart (pairFst x)
  let i := targetSlabUnaryAddress (targetSlabBranchFree x) (fields.drop 1)
  let slot := Nat.fromBitsLE (targetSlabSlotWord (pairFst x))
  staticSlabCoefficientReply (slabBoxWord slot (3 ^ i) 0 (fields[0]?.getD false)
    (decide (targetSlabLowerNegative chart i))) (targetSlabBitWord (pairFst x))

private theorem endpointBoxBranch_mem_FP : endpointBoxBranch ∈ FP := by
  have i := targetSlabUnaryAddress_unary targetSlabBranchFree_unary
    (drop_mem_FP pairSnd_mem_FP (.const 1))
  have side := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)
  have lower := targetSlabLowerNegative_fpPred (mem_FP_comp pairFst_mem_FP targetSlabChart_mem_FP) i
  have coeff := slabBoxBranch_mem_FP i targetSlabBranchSlot_mem_FP (constFn_mem_FP []) side lower
  have run := staticSlabCoefficientReply_mem_FP coeff targetSlabBranchBit_mem_FP
  unfold endpointBoxBranch
  simpa only [Function.comp_apply, show Nat.fromBitsLE [] = 0 from rfl, Bool.decide_eq_true] using
    run

/-- The selected derivative link counts matching quadratic products. Its paired bound
compares the two squared auxiliary variables. -/
def endpointDerivativeBranch (x : List Bool) : List Bool :=
  let req := pairFst x
  let fields := pairSnd x
  let source := targetSlabBranchSource x
  let f := targetSlabBranchFree x
  let d := targetSlabBranchDimension x
  let g := (pairFst (targetSlabGates req)).length
  let base := f + (d + d)
  let j := targetSlabUnaryAddress f (fields.drop 1)
  let slot := Nat.fromBitsLE (targetSlabSlotWord req)
  let row := 3 ^ (base + g + j)
  let tolerance := 3 ^ (base + g + f + d * 4)
  let count := slabRowMultiplicity d slot (fun i => 3 ^ (f + i))
    (fun i => 3 ^ (base + targetMachineDerivativeGate source i j))
  let full := !(chartPacketFace (targetSlabChart req))[0]?.getD false
  let code := if fields[0]?.getD false then endpointDerivativeBoundWord slot tolerance row d full
    else endpointDerivativeLinkWord slot row count
  staticSlabCoefficientReply code (targetSlabBitWord req)

/-- A derivative read only counts matching terms of the already compiled finite chart. -/
theorem endpointDerivativeBranch_mem_FP : endpointDerivativeBranch ∈ FP := by
  let f := targetSlabBranchFree_unary
  let d := targetSlabBranchDimension_unary
  let g := UnaryFn.length (mem_FP_comp (mem_FP_comp pairFst_mem_FP targetSlabGates_mem_FP)
    pairFst_mem_FP)
  let base := f.add (d.add d)
  let j := targetSlabUnaryAddress_unary f (drop_mem_FP pairSnd_mem_FP (.const 1))
  let slot := DirectoryNat.read targetSlabBranchSlot_mem_FP
  let row := unaryPowThree_bits_mem_FP ((base.add g).add j)
  let tolerance := unaryPowThree_bits_mem_FP (((base.add g).add f).add (d.mul (.const 4)))
  let full := (FPPred.getBit (mem_FP_comp (mem_FP_comp pairFst_mem_FP targetSlabChart_mem_FP)
    chartPacketFace_mem_FP) (UnaryFn.const 0)).not
  let normal := unaryPowThree_bits_mem_FP ((f.comp pairFst_mem_FP).add UnaryFn.index)
  let pointer := targetMachineDerivativeGate_unary
    (mem_FP_comp pairFst_mem_FP targetSlabBranchSource_mem_FP) UnaryFn.index
    (j.comp pairFst_mem_FP)
  let derivative := unaryPowThree_bits_mem_FP ((base.comp pairFst_mem_FP).add pointer)
  let N (x : List Bool) (i : ℕ) := (3 : ℕ) ^ (targetSlabBranchFree x + i)
  let G (x : List Bool) (i : ℕ) := (3 : ℕ) ^ (targetSlabBranchFree x +
    (targetSlabBranchDimension x + targetSlabBranchDimension x) +
    targetMachineDerivativeGate (targetSlabBranchSource x) i
      (targetSlabUnaryAddress (targetSlabBranchFree x) ((pairSnd x).drop 1)))
  have count := slabRowMultiplicity_unary (N := N) (G := G) d slot normal derivative
  have bound := endpointDerivativeBoundWord_mem_FP slot tolerance row (bits_mem_FP d) full
  have link := endpointDerivativeLinkWord_mem_FP slot row (bits_mem_FP count)
  have code := FPPred.ite_mem_FP (FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)) bound link
  refine mem_FP_of_eq (staticSlabCoefficientReply_mem_FP code targetSlabBranchBit_mem_FP)
    fun x => ?_
  simp only [endpointDerivativeBranch, Function.comp_apply, Bool.decide_eq_true, decide_not, N, G]

/-- Decode a chart atom's ordinal and read its signed coefficient, with no oracle request. -/
def endpointStaticCoefficientWorker (x : List Bool) : List Bool :=
  let request := pairFst x
  let f := chartPacketFreeCount (targetSlabChart request)
  let g := (pairFst (targetSlabGates request)).length
  let d := targetMachineDimension (targetSlabSource request)
  let tag := (slabAtomAddress f g d (Nat.fromBitsLE (pairSnd x))).code
  let run := fun F w => F (pair request w)
  resolveSlabAtomWord (run targetSlabGateBranch) (run endpointMaximumBranch)
    (run endpointOffPivotBranch) (run endpointBoxBranch) (run endpointDerivativeBranch)
    (run endpointNormalBinBranch) (run endpointFreeOutputBranch) tag

/-- The chart atom counter and all seven branches run in polynomial time. -/
theorem endpointStaticCoefficientWorker_mem_FP : endpointStaticCoefficientWorker ∈ FP := by
  have chart := mem_FP_comp pairFst_mem_FP targetSlabChart_mem_FP
  have gates := mem_FP_comp pairFst_mem_FP targetSlabGates_mem_FP
  have source := mem_FP_comp pairFst_mem_FP targetSlabSource_mem_FP
  have tag := slabAtomAddressCode_mem_FP (bits_mem_FP (chartPacketFreeCount_unary.comp chart))
    (bits_mem_FP (UnaryFn.length (mem_FP_comp gates pairFst_mem_FP)))
    (bits_mem_FP (targetMachineDimension_unary.comp source)) pairSnd_mem_FP
  have packet := mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP
  exact mem_FP_of_eq (resolveSlabAtomWord_mem_FP
    (mem_FP_comp packet targetSlabGateBranch_mem_FP) (mem_FP_comp packet
      endpointMaximumBranch_mem_FP)
    (mem_FP_comp packet endpointOffPivotBranch_mem_FP) (mem_FP_comp packet endpointBoxBranch_mem_FP)
    (mem_FP_comp packet endpointDerivativeBranch_mem_FP)
    (mem_FP_comp packet endpointNormalBinBranch_mem_FP)
    (mem_FP_comp packet endpointFreeOutputBranch_mem_FP) tag) fun x => by
      simp only [endpointStaticCoefficientWorker, Function.comp_apply, pairFst_pair, pairSnd_pair,
        Nat.fromBitsLE_bits]

variable {ι : Type*} {d f L : ℕ} {source : List Bool}
  {p : TargetRationalProgram ι} {free : ι ≃ Fin f} {literals : RationalProgramLiterals p}
  {lo : ι → ℤ} {out : Fin d → Fin p.size} {Dout : Fin d → ι → Fin p.size}
  {m : Fin d → Fin (targetRadiusExponent d L + 1)}

local notation "V" => (squaredSlabVars f p.size d + (d * 4 + 1))

private theorem endpointBaseBranches_spec (data : TargetSlabReadback source p free literals lo
    out Dout m) (start bit : ℕ) (pivot : Fin d) (full : Bool) {slot : ℕ}
    (fits : slot < 3 ^ (V + 1)) :
    let req := targetSlabRequest source start pivot.val slot bit
    let wire := endpointSlabWireOrder (d := d) p free
    let reply (a : TargetSlabAtomLabel p d) := [false, signedCoefficientBit
      ((rename wire (endpointSlabAtom p literals.literal lo out Dout pivot full a)).coeff
        (denseMonomial (V + 1) 3 slot)) bit]
    (∀ i : Fin d × Bool, ∀ g : Fin p.size,
        targetSlabGateBranch (pair req g.val.bits) = reply (.inl (i, .inl g))) ∧
      (∀ i : Fin d, ∀ negative : Bool, endpointMaximumBranch (pair req (negative :: i.val.bits)) =
        reply (.inl ((i, negative), .inr (.inl ())))) ∧
      ∀ j : ι, ∀ upper : Bool, endpointBoxBranch (pair req (upper :: (free j).val.bits)) =
        reply (.inr (.inl (.inl (j, upper)))) := by
  obtain ⟨src, _, _, position, address⟩ := targetSlabRequest_fields source start pivot.val slot bit
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i g
    simp only [targetSlabGateBranch, targetSlabGates, targetSlabBranchFree,
      targetSlabBranchDimension,
      targetSlabBranchSource, pairFst_pair, pairSnd_pair, src, position, address, data.gateCount,
      data.freeCount, data.dimension, targetSlabUnaryAddress, Nat.fromBitsLE_bits,
      min_eq_left g.isLt.le, data.gateAt, endpointSlabAtom, rename_rename]
    rw [endpointGateCoefficientWord_spec p free literals g fits, endpointStaticReply_read]
  · intro i negative
    simp only [endpointMaximumBranch, targetSlabBranchFree, targetSlabBranchDimension,
      targetSlabBranchSource, pairFst_pair, pairSnd_pair, src, position, address, data.freeCount,
      data.dimension, targetSlabUnaryAddress, List.drop_succ_cons, List.drop_zero,
      List.getElem?_cons_zero, Option.getD_some, Nat.fromBitsLE_bits, min_eq_left i.isLt.le,
      endpointSlabAtom, map_sub, rename_X, rename_C]
    rw [← endpointSlabWire_normal p free i, endpointMaximumWord_spec fits, endpointStaticReply_read]
  · intro j upper
    cases upper <;>
      simp only [endpointBoxBranch, targetSlabBranchFree, targetSlabBranchSource, targetSlabChart,
        pairFst_pair, pairSnd_pair, src, position, address, data.freeCount, targetSlabUnaryAddress,
        List.drop_succ_cons, List.drop_zero, List.getElem?_cons_zero, Option.getD_some,
        Nat.fromBitsLE_bits, min_eq_left (free j).isLt.le, endpointSlabAtom, Bool.false_eq_true,
        ite_false, ite_true, map_sub, map_one, rename_X, rename_C]
    all_goals rw [← endpointSlabWire_free (d := d) p free j, endpointBoxWord_spec fits,
      endpointStaticReply_read]
    · rw [endpointSlabWire_free (d := d) p free j]
      simpa only [Bool.false_eq_true, ite_false] using congrArg
        (fun low => [false, signedCoefficientBit
          ((X (endpointSlabWireOrder (d := d) p free (.inl (.inl (.inl j)))) - C low).coeff
            (denseMonomial (V + 1) 3 slot)) bit]) (data.lowerAt j).symm
    · rfl

private theorem endpointDerivativeBranch_spec (data : TargetSlabReadback source p free literals lo
    out Dout m) (start bit : ℕ) (pivot : Fin d) (full : Bool)
    (wholeChart : (!(chartPacketFace (targetMachineChartSource source))[0]?.getD false) = full)
    (j : ι) (upper : Bool) {slot : ℕ} (fits : slot < 3 ^ (V + 1)) :
    let req := targetSlabRequest source start pivot.val slot bit
    let wire := endpointSlabWireOrder (d := d) p free
    endpointDerivativeBranch (pair req (upper :: (free j).val.bits)) = [false, signedCoefficientBit
      ((rename wire (endpointSlabAtom p literals.literal lo out Dout pivot full
        (.inr (.inl (.inr (.inl (j, upper))))))).coeff (denseMonomial (V + 1) 3 slot)) bit] := by
  obtain ⟨src, _, _, position, address⟩ := targetSlabRequest_fields source start pivot.val slot bit
  simp only [endpointDerivativeBranch, targetSlabBranchFree, targetSlabBranchDimension,
    targetSlabBranchSource, targetSlabGates, targetSlabChart, pairFst_pair, pairSnd_pair, src,
    position, address, data.gateCount, data.freeCount, data.dimension, targetSlabUnaryAddress,
    List.drop_succ_cons, List.drop_zero, List.getElem?_cons_zero, Option.getD_some,
    Nat.fromBitsLE_bits, min_eq_left (free j).isLt.le, wholeChart, endpointSlabAtom]
  let wire := endpointSlabWireOrder (d := d) p free
  let row := wire (.inr (.inl j))
  let tol := wire (.inr (.inr (.inl .tolerance)))
  have numRow : row.val = f + (d + d) + p.size + (free j).val :=
    endpointSlabWire_row p free j
  have numTol : tol.val = f + (d + d) + p.size + f + d * 4 := by
    rw [show tol.val = squaredSlabVars f p.size d + (endpointConstantOrder d .tolerance).val
      from endpointSlabWire_constant p free .tolerance, endpointConstantOrder_tolerance]
    rfl
  rw [← numRow, ← numTol]
  cases upper
  · simp only [Bool.false_eq_true, ite_false, map_sub, rename_X, rename_rename]
    have h := endpointDerivativeLinkWord_spec p (wire ∘ Sum.inl) Dout j row fits
      (fun i => 3 ^ (f + i)) (fun i => 3 ^ (f + (d + d) + targetMachineDerivativeGate source i
        (free j).val)) (fun i => by
          change _ = 3 ^ (wire (.inl (.inl (.inr (.inl i))))).val
          rw [show (wire (.inl (.inl (.inr (.inl i))))).val = f + i.val from
            endpointSlabWire_normal p free i])
      (fun i => by
        change _ = 3 ^ (wire (.inl (.inr (Dout i j)))).val
        rw [data.derivativeAt, show (wire (.inl (.inr (Dout i j)))).val =
          f + (d + d) + (Dout i j).val from endpointSlabWire_gate p free (Dout i j)])
    rw [h, endpointStaticReply_read]
  · simp only [ite_true, map_sub, map_mul, rename_C, map_pow, rename_X]
    have different : tol ≠ row := fun e => by cases wire.injective e
    rw [endpointDerivativeBoundWord_spec fits tol row different, endpointStaticReply_read]

/-- A static coefficient is recovered from the same atom label, chart, and bit address as in
the symbolic elimination formula. -/
theorem endpointStaticCoefficientWorker_spec (data : TargetSlabReadback source p free literals lo
    out Dout m) (start bit : ℕ) (pivot : Fin d) (full : Bool)
    (wholeChart : (!(chartPacketFace (targetMachineChartSource source))[0]?.getD false) = full)
    (a : TargetSlabAtomLabel p d) {slot : ℕ} (fits : slot < 3 ^ (V + 1)) :
    let req := targetSlabRequest source start pivot.val slot bit
    let wire := endpointSlabWireOrder (d := d) p free
    endpointStaticCoefficientWorker (pair req (slabAtomOrder free p a).val.bits) =
      [false, signedCoefficientBit
        ((rename wire (endpointSlabAtom p literals.literal lo out Dout pivot full a)).coeff
          (denseMonomial (V + 1) 3 slot)) bit] := by
  have hsource := (targetSlabRequest_fields source start pivot.val slot bit).1
  simp only [endpointStaticCoefficientWorker, pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits,
    targetSlabChart, targetSlabGates, hsource, data.freeCount, data.gateCount, data.dimension,
    slabAtomAddress_spec, resolveSlabAtomWord_spec]
  obtain ⟨gate, maximum, box⟩ := endpointBaseBranches_spec data start bit pivot full fits
  rcases a with ⟨⟨i, negative⟩, g | (⟨⟩ | j)⟩ |
    ((⟨j, upper⟩ | (⟨j, upper⟩ | ⟨i, side⟩)) | ⟨⟩)
  · exact gate (i, negative) g
  · exact maximum i negative
  · exact endpointOffPivotBranch_spec data start bit pivot j negative full fits
  · exact box j upper
  · exact endpointDerivativeBranch_spec data start bit pivot full wholeChart j upper fits
  · exact endpointNormalBinBranch_spec data start bit pivot i side full fits
  · exact endpointFreeOutputBranch_spec data start bit pivot full fits

end Sandwich
