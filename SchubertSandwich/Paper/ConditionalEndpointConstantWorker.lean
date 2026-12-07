import SchubertSandwich.Paper.ConditionalEndpointConstantProgram
import SchubertSandwich.Paper.ConditionalEndpointWireAddresses
import SchubertSandwich.Paper.ConditionalEndpointMachineShape

/-! # Decode a constant atom and issue its one possible prefix-membership request -/

noncomputable section

namespace Sandwich

open Complexity RelativizedClasses PolynomialSystems

attribute [local irreducible] targetMachineGateTable targetMachineChartSource

private abbrev requestSource (x : List Bool) := targetSlabSource (pairFst x)
private theorem requestSource_mem_FP : requestSource ∈ FP :=
  mem_FP_comp (f := pairFst) (g := targetSlabSource) pairFst_mem_FP targetSlabSource_mem_FP

private abbrev dimension (x : List Bool) := targetMachineDimension (requestSource x)
private theorem dimension_unary : UnaryFn dimension :=
  targetMachineDimension_unary.comp requestSource_mem_FP

private abbrev freeCount (x : List Bool) :=
  chartPacketFreeCount (targetMachineChartSource (requestSource x))

private theorem freeCount_unary : UnaryFn freeCount :=
  chartPacketFreeCount_unary.comp (mem_FP_comp requestSource_mem_FP
    targetMachineChartSource_mem_FP)

private abbrev gateCount (x : List Bool) := (pairFst (targetMachineGateTable (requestSource
  x))).length
private theorem gateCount_unary : UnaryFn gateCount :=
  .length (mem_FP_comp (mem_FP_comp requestSource_mem_FP targetMachineGateTable_mem_FP)
    pairFst_mem_FP)

/-- A constant ordinal determines its short field, coordinate and one wire address. -/
def endpointConstantWorker (b : Polynomial ℕ) (x : List Bool) : List Bool :=
  let req := pairFst x
  let source := requestSource x
  let d := dimension x
  let f := freeCount x
  let g := gateCount x
  let atom := targetSlabUnaryAddress (d * 4) (pairSnd x)
  let i := atom / 4
  let kind := if atom = d * 4 then 4 else atom % 4
  let bin := Nat.fromBitsLE (targetMachineBinAt source i)
  let power := 3 ^ (squaredSlabVars f g d + atom)
  endpointConstantCoefficientReply (endpointMachineSpacing b source) d
    (Nat.fromBitsLE (targetMachineLengthWord source)) (Nat.fromBitsLE (targetSlabStartWord req))
    (i + 1) bin kind power (Nat.fromBitsLE (targetSlabSlotWord req))
    (Nat.fromBitsLE (targetSlabBitWord req))

/-- Preparing a query or an immediate coefficient answer takes polynomial time. -/
theorem endpointConstantWorker_mem_FP (b : Polynomial ℕ) : endpointConstantWorker b ∈ FP := by
  let d := dimension_unary
  let f := freeCount_unary
  let g := gateCount_unary
  let limit := d.mul (.const 4)
  let maxOrdinal := targetSlabUnaryAddress_unary limit pairSnd_mem_FP
  let divided := (DirectoryNat.div (bits_mem_FP maxOrdinal) (.constant 4))
  let i := (UnaryFn.fromBitsLE_min divided d).of_eq (fun x => by
    rw [Nat.fromBitsLE_bits, min_eq_left]
    exact Nat.div_le_of_le_mul
      (by simpa only [targetSlabUnaryAddress, Nat.mul_comm] using
        min_le_right (Nat.fromBitsLE (pairSnd x)) (dimension x * 4)))
  let kind := FPPred.ite_mem_FP (FPPred.eq maxOrdinal limit) (constFn_mem_FP (4 : ℕ).bits)
    (DirectoryNat.mod (bits_mem_FP maxOrdinal) (.constant 4))
  have kindFP : DirectoryNat (fun x =>
      let atom := targetSlabUnaryAddress (dimension x * 4) (pairSnd x)
      if atom = dimension x * 4 then 4 else atom % 4) := by
    refine mem_FP_of_eq kind (fun x => ?_)
    split <;> rename_i h <;> simp [h]
  let vars := ((f.add (d.add d)).add g).add f
  have hbin := DirectoryNat.read (targetMachineBinAt_mem_FP requestSource_mem_FP i)
  have length := DirectoryNat.read (mem_FP_comp (f := requestSource) (g := targetMachineLengthWord)
    requestSource_mem_FP targetMachineLengthWord_mem_FP)
  have start := DirectoryNat.read (mem_FP_comp (f := pairFst) (g := targetSlabStartWord)
    pairFst_mem_FP targetSlabStartWord_mem_FP)
  have slot := DirectoryNat.read (mem_FP_comp (f := pairFst) (g := targetSlabSlotWord)
    pairFst_mem_FP targetSlabSlotWord_mem_FP)
  have bit := DirectoryNat.read (mem_FP_comp (f := pairFst) (g := targetSlabBitWord)
    pairFst_mem_FP targetSlabBitWord_mem_FP)
  exact endpointConstantCoefficientReply_mem_FP
    (bits_mem_FP ((endpointMachineSpacing_unary b).comp requestSource_mem_FP)) (bits_mem_FP d)
    length start (bits_mem_FP (i.add (.const 1))) hbin kindFP
    (unaryPowThree_bits_mem_FP (vars.add maxOrdinal)) slot bit

private theorem endpointOrdinalFields {d L : ℕ}
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (lookup : ℕ → ℕ)
    (lookupAt : ∀ i : Fin d, lookup i.val = (m i).val) (c : EndpointSlabConstant d) :
    let ordinal := (endpointConstantOrder d c).val
    let kind := if ordinal = d * 4 then 4 else ordinal % 4
    kind = (endpointConstantFields m c).2.2 ∧
      (kind ≠ 4 → (ordinal / 4 + 1, lookup (ordinal / 4)) =
        ((endpointConstantFields m c).1, (endpointConstantFields m c).2.1)) := by
  have indexed (i : Fin d) (j : ℕ) (hj : j < 4) :
      (if i.val * 4 + j = d * 4 then 4 else (i.val * 4 + j) % 4) = j ∧
      ((if i.val * 4 + j = d * 4 then 4 else (i.val * 4 + j) % 4) ≠ 4 →
        ((i.val * 4 + j) / 4 + 1, lookup ((i.val * 4 + j) / 4)) =
        (targetCoordinateNumber i, (m i).val)) := by
    have hi := i.isLt
    rw [ite_eq_right (by omega), show (i.val * 4 + j) % 4 = j by omega,
      show (i.val * 4 + j) / 4 = i.val by omega, lookupAt i]
    simp [targetCoordinateNumber]
  cases c with
  | tolerance => simp [endpointConstantOrder_tolerance, endpointConstantFields]
  | midpoint i =>
    simpa only [endpointConstantOrder_values i |>.1, endpointConstantFields, Nat.add_zero] using
      indexed i 0 (by decide)
  | halfLength i =>
    simpa only [endpointConstantOrder_values i |>.2.1, endpointConstantFields] using
      indexed i 1 (by decide)
  | lower i =>
    simpa only [endpointConstantOrder_values i |>.2.2.1, endpointConstantFields] using
      indexed i 2 (by decide)
  | upper i =>
    simpa only [endpointConstantOrder_values i |>.2.2.2, endpointConstantFields] using
      indexed i 3 (by decide)

/-- The machine locates the defining constant and reads precisely its signed coefficient plan. -/
theorem endpointConstantWorker_spec {ι : Type*} {d f L : ℕ}
    {source : List Bool} {p : TargetRationalProgram ι} {free : ι ≃ Fin f}
    {literals : RationalProgramLiterals p} {lo : ι → ℤ} {out : Fin d → Fin p.size}
    {Dout : Fin d → ι → Fin p.size} {bins : Fin d → Fin (targetRadiusExponent d L + 1)}
    (data : TargetSlabReadback source p free literals lo out Dout bins) (b : Polynomial ℕ)
    (start pivot slot bit : ℕ) (c : EndpointSlabConstant d)
    (fits : slot < 3 ^ (squaredSlabVars f p.size d + (d * 4 + 1) + 1)) :
    let i := (endpointConstantOrder d c).val
    let wire := fun a => endpointSlabWireOrder p free (.inr (.inr (.inl a)))
    endpointConstantWorker b (pair (targetSlabRequest source start pivot slot bit) i.bits) =
      endpointLiteralReplyWord (endpointConstantSignedPlan wire (endpointMachineSpacing b source)
        start bins c (denseMonomial _ 3 slot) bit) := by
  let i := (endpointConstantOrder d c).val
  have hi : i ≤ d * 4 := Nat.le_of_lt_succ (endpointConstantOrder d c).isLt
  obtain ⟨hs, hstart, _, hslot, hbit⟩ := targetSlabRequest_fields source start pivot slot bit
  let lookup := fun a => Nat.fromBitsLE (targetMachineBinAt source a)
  have decoded := endpointOrdinalFields bins lookup data.binAt c
  have plan := endpointConstantCoefficientReply_eq (endpointMachineSpacing b source) start
    (fun a => endpointSlabWireOrder p free (.inr (.inr (.inl a)))) bins c fits bit
  dsimp only at decoded plan
  rw [endpointSlabWire_constant] at plan
  simp only [endpointConstantWorker, requestSource, dimension, freeCount, gateCount,
    pairFst_pair, pairSnd_pair, hs, hstart, hslot, hbit, data.dimension, data.freeCount,
    data.gateCount, data.tableLength, targetSlabUnaryAddress, Nat.fromBitsLE_bits]
  dsimp only [i] at hi
  rw [min_eq_left hi, decoded.1, ← plan]
  by_cases hkind : (endpointConstantFields bins c).2.2 = 4
  · have hc : c = .tolerance := by
      cases c <;> simp_all only [endpointConstantFields, Nat.reduceEqDiff]
    subst c
    exact endpointConstantReply_tolerance _ _ _ _ _ _ _ _ _
  · have fields := decoded.2 (fun same => hkind (decoded.1.symm.trans same))
    have coordinate := congrArg Prod.fst fields
    have bin := congrArg Prod.snd fields
    dsimp only [lookup] at coordinate bin
    rw [coordinate, bin]

end Sandwich
