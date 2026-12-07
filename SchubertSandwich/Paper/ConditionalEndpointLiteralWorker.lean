import SchubertSandwich.Paper.ConditionalEndpointConstantWorker
import SchubertSandwich.Paper.ConditionalEndpointStaticBranches
import SchubertSandwich.Paper.ConditionalEndpointSyntaxWord
import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.TapeReader

/-! # The compact literal reader for the Renegar input tape -/

noncomputable section

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

attribute [local irreducible] targetMachineChartSource targetMachineGateTable
  targetSlabLiteralSource
  targetSlabSource

private def constantCount (source : List Bool) : ℕ := targetMachineDimension source * 4 + 1
private theorem constantCount_unary : UnaryFn constantCount :=
  (targetMachineDimension_unary.mul (.const 4)).add (.const 1)

private def coefficientWorker (b : Polynomial ℕ) (packet : List Bool) : List Bool :=
  let req := pairFst packet
  let n := constantCount (targetSlabSource req)
  let atom := Nat.fromBitsLE (pairSnd packet)
  if atom < n then endpointConstantWorker b packet
  else endpointStaticCoefficientWorker (pair req (atom - n).bits)

private theorem coefficientWorker_mem_FP (b : Polynomial ℕ) : coefficientWorker b ∈ FP := by
  let source := mem_FP_comp pairFst_mem_FP targetSlabSource_mem_FP
  let constants := DirectoryNat.ofUnary (constantCount_unary.comp source)
  let atom := DirectoryNat.read pairSnd_mem_FP
  exact FPPred.ite_mem_FP (atom.lt constants) (endpointConstantWorker_mem_FP b)
    (mem_FP_comp (mem_FP_pair pairFst_mem_FP (atom.sub constants))
      endpointStaticCoefficientWorker_mem_FP)

private def relationWorker (x : List Bool) : List Bool :=
  let source := targetSlabLiteralSource (pairFst x)
  let fields := pairSnd x
  let atom := Nat.fromBitsLE (pairFst fields)
  let n := constantCount source
  if atom < n then [false, decide (Nat.fromBitsLE (pairSnd fields) = 1)]
  else squaredSlabRelationWorker (pair (pairFst x) (pair (atom - n).bits (pairSnd fields)))

private theorem relationWorker_mem_FP : relationWorker ∈ FP := by
  let source := mem_FP_comp pairFst_mem_FP targetSlabLiteralSource_mem_FP
  let count := bits_mem_FP (constantCount_unary.comp source)
  let atom := DirectoryNat.read (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)
  let bit := DirectoryNat.read (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP)
  let direct := Cobham.appendFn_mem_FP (constFn_mem_FP [false])
    (FPPred.flag_mem_FP (bit.eq (.constant 1)))
  exact FPPred.ite_mem_FP (atom.lt count) direct
    (mem_FP_comp (g := squaredSlabRelationWorker) (mem_FP_pair pairFst_mem_FP (mem_FP_pair
      (atom.sub count)
      (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP))) squaredSlabRelationWorker_mem_FP)

private def booleanWorker (b : Polynomial ℕ) (x : List Bool) : List Bool :=
  let source := targetSlabLiteralSource (pairFst x)
  let fields := pairSnd x
  let f := chartPacketFreeCount (targetMachineChartSource source)
  let g := (pairFst (targetMachineGateTable source)).length
  let d := targetMachineDimension source
  let stride := (endpointMachineShape b source).nodeStride
  [false, slabBooleanLiteral (endpointSlabSyntaxWord f g d) stride
    (Nat.fromBitsLE (pairFst fields)) (Nat.fromBitsLE (pairSnd fields))]

private theorem booleanWorker_mem_FP (b : Polynomial ℕ) : booleanWorker b ∈ FP := by
  have source := mem_FP_comp pairFst_mem_FP targetSlabLiteralSource_mem_FP
  let f := chartPacketFreeCount_unary.comp (mem_FP_comp source targetMachineChartSource_mem_FP)
  let g := UnaryFn.length (mem_FP_comp (mem_FP_comp source targetMachineGateTable_mem_FP)
    pairFst_mem_FP)
  let d := targetMachineDimension_unary.comp source
  have stride := (endpointMachineShape_strides b).2.2.2.2.comp source
  have word := endpointSlabSyntaxWord_mem_FP f g d
  have node := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have bit := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP [false])
    (slabBooleanLiteral_mem_FP word node stride bit)) fun x => ?_
  simp only [booleanWorker, Function.comp_apply, List.singleton_append, Nat.fromBitsLE_bits]

/-- A Renegar input read returns an immediate bit or a single compact membership address. -/
def endpointLiteralWorker (b : Polynomial ℕ) (x : List Bool) : List Bool :=
  let shape := endpointMachineShape b (targetSlabLiteralSource x)
  let address := qeLiteralAddressCode (shape.literalAddress (Nat.fromBitsLE (pairSnd x)))
  let coeff := fun y => coefficientWorker b (targetSlabCoefficientPacket (pair x y))
  resolveSlabLiteralWord coeff (fun y => relationWorker (pair x y))
    (fun y => booleanWorker b (pair x y)) address

attribute [local irreducible] coefficientWorker relationWorker booleanWorker endpointMachineShape

/-- Only compact binary fields are manipulated while determining the input reply. -/
theorem endpointLiteralWorker_mem_FP (b : Polynomial ℕ) : endpointLiteralWorker b ∈ FP := by
  let source := targetSlabLiteralSource_mem_FP
  obtain ⟨dense, total, atom, coeff, node⟩ := endpointMachineShape_strides b
  have calls := qeLiteralAddressCode_mem_FP (Shape := endpointMachineShape b ∘
    targetSlabLiteralSource)
    pairSnd_mem_FP (dense.comp source) (total.comp source) (atom.comp source) (coeff.comp source)
    (node.comp source)
  have coeff := mem_FP_comp (f := targetSlabCoefficientPacket) (g := coefficientWorker b)
    targetSlabCoefficientPacket_mem_FP (coefficientWorker_mem_FP b)
  have word := resolveSlabLiteralWord_mem_FP coeff relationWorker_mem_FP
    (booleanWorker_mem_FP b) calls
  exact mem_FP_of_eq word fun _ => rfl

/-- Interpret either a static reply or the answer to one compact membership address. -/
noncomputable def endpointReadReply (A : Set ℕ) (word : List Bool) : Bool := by
  classical
  exact if word[0]?.getD false then decide (Nat.fromBitsLE (word.drop 1) ∈ A)
    else word[1]?.getD false

/-- The short reply encoding preserves both literal answers and membership addresses. -/
theorem endpointReadReply_spec (A : Set ℕ) (plan : Bool ⊕ ℕ) : (by
    classical
    exact endpointReadReply A (endpointLiteralReplyWord plan) =
      plan.elim id (fun r => decide (r ∈ A))) := by
  classical
  rcases plan with (value | r)
  · cases value <;> rfl
  · simp only [endpointReadReply, endpointLiteralReplyWord, List.getElem?_cons_zero,
      Option.getD_some, ite_true, List.drop_succ_cons, List.drop_zero, Nat.fromBitsLE_bits,
      Sum.elim_inr]

variable {ι : Type*} {d f L : ℕ} {source : List Bool}
  {p : TargetRationalProgram ι} {free : ι ≃ Fin f} {literals : RationalProgramLiterals p}
  {lo : ι → ℤ} {out : Fin d → Fin p.size} {Dout : Fin d → ι → Fin p.size}
  {m : Fin d → Fin (targetRadiusExponent d L + 1)}

local notation "V" => (squaredSlabVars f p.size d + (d * 4 + 1))

private theorem endpointCoefficientWorker_readback (data : TargetSlabReadback source p free literals
    lo out Dout m) (b : Polynomial ℕ) (start : ℕ) (pivot : Fin d) (full : Bool)
    (wholeChart : (!(chartPacketFace (targetMachineChartSource source))[0]?.getD false) = full)
    (table : Fin L → Bool) (label : EndpointSlabConstant d ⊕ TargetSlabAtomLabel p d)
    {slot : ℕ} (fits : slot < 3 ^ (V + 1)) (bit : ℕ) :
    let spacing := endpointMachineSpacing b source
    let req := targetSlabRequest source start pivot.val slot bit
    0 < spacing → endpointReadReply (endpointPrefixOracle start table) (coefficientWorker b
      (pair req (endpointSlabAtomOrder p free label).val.bits)) = signedCoefficientBit
        ((MvPolynomial.rename (endpointSlabWireOrder p free)
          (endpointPolynomial p literals.literal lo out Dout pivot full spacing start table m
            label)).coeff (denseMonomial (V + 1) 3 slot)) bit := by
  classical
  intro spacing req positive
  have sz : targetSlabSource req = source :=
    (targetSlabRequest_fields source start pivot.val slot bit).1
  simp only [coefficientWorker, constantCount, pairFst_pair, pairSnd_pair, sz, data.dimension,
    Nat.fromBitsLE_bits]
  cases label with
  | inl c =>
    have ordinal : (endpointSlabAtomOrder p free (.inl c)).val =
        (endpointConstantOrder d c).val := rfl
    rw [ordinal, ite_eq_left (endpointConstantOrder d c).isLt,
      endpointConstantWorker_spec data b start pivot.val slot bit c fits, endpointReadReply_spec]
    exact endpointCoefficientPlan_correct p free literals.literal lo out Dout pivot full
      spacing start positive table m (.inl c) slot bit
  | inr a =>
    have ordinal : (endpointSlabAtomOrder (d := d) p free (.inr a)).val =
        d * 4 + 1 + (slabAtomOrder free p a).val := rfl
    rw [ordinal, ite_eq_right (by omega), Nat.add_sub_cancel_left,
      endpointStaticCoefficientWorker_spec data start bit pivot full wholeChart a fits]
    rfl

private theorem endpointPriorSign (a : TargetSlabAtomLabel p d) :
    endpointSlabAtomSign p a = squaredSlabAtomSign p a := by
  rcases a with ⟨_, _⟩ | ((_ | (⟨j, upper⟩ | _)) | _)
  all_goals try rfl
  cases upper <;> rfl

private theorem relationAt (formula : RealQEFormula) (i : Fin formula.atomCount) (bit : ℕ) :
    (formula.addressBit 2 (.relation i.val bit)).getD false =
      (signTag (formula.sign i)).testBit bit := by
  simp only [RealQEFormula.addressBit, dite_eq_left i.isLt, Option.getD_some]

private theorem endpointRelationWorker_readback (data : TargetSlabReadback source p free literals
    lo out Dout m) (b : Polynomial ℕ) (start : ℕ) (pivot : Fin d) (full : Bool)
    (table : Fin L → Bool) (label : EndpointSlabConstant d ⊕ TargetSlabAtomLabel p d)
    (address : ℕ) {bit : ℕ} (fits : bit < 3) :
    let spacing := endpointMachineSpacing b source
    let F := endpointEliminationFormula p free literals.literal lo out Dout pivot full spacing
      start table m
    let context := pair source (pair start.bits pivot.val.bits)
    let i := endpointSlabAtomOrder p free label
    relationWorker (pair (pair context address.bits) (pair i.val.bits bit.bits)) =
      [false, (F.addressBit 2 (.relation i.val bit)).getD false] := by
  let i := endpointSlabAtomOrder p free label
  have scalar (c : EndpointSlabConstant d) :
      (endpointSlabAtomOrder p free (.inl c)).val = (endpointConstantOrder d c).val := rfl
  have other (a : TargetSlabAtomLabel p d) : (endpointSlabAtomOrder p free (.inr a)).val =
      d * 4 + 1 + (slabAtomOrder free p a).val := rfl
  let F := endpointEliminationFormula p free literals.literal lo out Dout pivot full
    (endpointMachineSpacing b source) start table m
  have hi := relationAt F i bit
  have sign : F.sign i = Sum.elim (fun _ => .eq) (endpointSlabAtomSign p) label := by
    change Sum.elim _ _ ((endpointSlabAtomOrder p free).symm (endpointSlabAtomOrder p free label))
      = _
    rw [Equiv.symm_apply_apply]
  change _ = [false, (F.addressBit 2 (.relation i.val bit)).getD false]
  rw [hi, sign]
  simp only [relationWorker, targetSlabLiteralSource, pairFst_pair, pairSnd_pair,
    Nat.fromBitsLE_bits,
    constantCount, data.dimension]
  cases label with
  | inl c =>
    rw [ite_eq_left (by rw [scalar]; exact (endpointConstantOrder d c).isLt)]
    change [false, decide (bit = 1)] = [false, (signTag SignTest.eq).testBit bit]
    interval_cases bit <;> rfl
  | inr a =>
    rw [ite_eq_right (by rw [other]; omega)]
    simp only [squaredSlabRelationWorker, targetSlabLiteralSource, pairFst_pair, pairSnd_pair,
      Nat.fromBitsLE_bits, data.freeCount, data.gateCount, data.dimension, other,
      Nat.add_sub_cancel_left, Sum.elim_inr, endpointPriorSign]
    let F0 := squaredChartSlabFormula (d := d) p free (fun _ => 0)
    let j : Fin F0.atomCount := slabAtomOrder free p a
    rw [squaredSlabRelation_spec p free (fun _ => 0) j fits, relationAt F0 j bit]
    have same : F0.sign j = squaredSlabAtomSign p a := by
      change squaredSlabAtomSign p ((slabAtomOrder free p).symm (slabAtomOrder free p a)) = _
      rw [Equiv.symm_apply_apply]
    rw [same]

/-- The selected packed literal subroutine evaluates the corresponding dense elimination bit. -/
theorem endpointLiteralWorker_readback (data : TargetSlabReadback source p free literals lo out
  Dout m)
    (b : Polynomial ℕ) (start : ℕ) (pivot : Fin d) (full : Bool)
    (wholeChart : (!(chartPacketFace (targetMachineChartSource source))[0]?.getD false) = full)
    (positive : 0 < endpointMachineSpacing b source) (table : Fin L → Bool) (address : ℕ) :
    let context := pair source (pair start.bits pivot.val.bits)
    let spacing := endpointMachineSpacing b source
    let F := endpointEliminationFormula p free literals.literal lo out Dout pivot full spacing
      start table m
    let width := endpointCoefficientWidth spacing d L 4
    endpointReadReply (endpointPrefixOracle start table)
      (endpointLiteralWorker b (pair context address.bits)) = (F.inputWord 2 width)[address]?.getD
        false := by
  let context := pair source (pair start.bits pivot.val.bits)
  let x := pair context address.bits
  let spacing := endpointMachineSpacing b source
  let F := endpointEliminationFormula p free literals.literal lo out Dout pivot full spacing
    start table m
  let width := endpointCoefficientWidth spacing d L 4
  have hx : targetSlabLiteralSource x = source := by
    simp only [x, context, targetSlabLiteralSource, pairFst_pair]
  have shape : endpointMachineShape b source = F.shape 2 width :=
    endpointMachineShape_spec data b start pivot full table
  change endpointReadReply _ (endpointLiteralWorker b x) = (F.inputWord 2 width)[address]?.getD
    false
  unfold endpointLiteralWorker
  rw [F.inputWord_getElem?_eq_indexed, RealQEFormula.indexedInputBit]
  simp only [hx, shape, show pairSnd x = address.bits from pairSnd_pair _ _, Nat.fromBitsLE_bits]
  cases decoded : (F.shape 2 width).literalAddress address with
  | none => rfl
  | some field =>
    have fits := (F.shape 2 width).literalAddress_fits address decoded
    rw [resolveSlabLiteralWord_spec]
    cases field with
    | relation i bit =>
      have hi : i < F.atomCount := fits.1
      let order := endpointSlabAtomOrder (d := d) p free
      let a := order.symm ⟨i, hi⟩
      have read := endpointRelationWorker_readback data b start pivot full table a address fits.2
      have e : (order a).val = i := congrArg Fin.val (order.apply_symm_apply ⟨i, hi⟩)
      change relationWorker (pair x (pair (order a).val.bits bit.bits)) = _ at read
      rw [e] at read
      change endpointReadReply _ (relationWorker (pair x (pair i.bits bit.bits))) = _
      rw [read]
      rfl
    | booleanNode node bit =>
      have widthFit : bit < (F.shape 2 width).nodeStride := fits.2
      change endpointReadReply _ (booleanWorker b (pair x (pair node.bits bit.bits))) = _
      simp only [booleanWorker, pairFst_pair, pairSnd_pair, hx, data.freeCount, data.gateCount,
        data.dimension, shape, Nat.fromBitsLE_bits, endpointSlabSyntaxWord_spec p free]
      change slabBooleanLiteral (formulaWord F.formula) (F.shape 2 width).nodeStride node bit = _
      rw [slabBooleanLiteral_spec F width node bit widthFit, Option.bind_some]
    | coefficient i slot bit =>
      have hi : i < F.atomCount := fits.1
      have hs : slot < 3 ^ (V + 1) := fits.2.1
      let order := endpointSlabAtomOrder (d := d) p free
      let a := order.symm ⟨i, hi⟩
      have read := endpointCoefficientWorker_readback data b start pivot full wholeChart table
        a hs bit positive
      have e : (order a).val = i := congrArg Fin.val (order.apply_symm_apply ⟨i, hi⟩)
      change endpointReadReply _ (coefficientWorker b
        (pair (targetSlabRequest source start pivot.val slot bit) (order a).val.bits)) = _ at read
      rw [e] at read
      have packet : targetSlabCoefficientPacket (pair x (pair i.bits (pair slot.bits bit.bits))) =
          pair (targetSlabRequest source start pivot.val slot bit) i.bits := by
        simp only [x, context, targetSlabCoefficientPacket, targetSlabRequest, pairFst_pair,
          pairSnd_pair]
      change endpointReadReply _ (coefficientWorker b
        (targetSlabCoefficientPacket (pair x (pair i.bits (pair slot.bits bit.bits))))) = _
      rw [packet, read, Option.bind_some]
      unfold RealQEFormula.addressBit
      dsimp only
      rw [dite_eq_left hi]
      rfl

end Sandwich
