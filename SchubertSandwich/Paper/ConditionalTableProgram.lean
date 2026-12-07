import SchubertSandwich.Paper.ConditionalTableWorkerFrame

/-! # Deterministic local steps of the table-bit stack program -/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses

private abbrev matchContext (word : List Bool) : List Bool := pairFst (pairSnd word)
private abbrev matchFields (word : List Bool) : List Bool := pairSnd (pairSnd word)
private abbrev matchSource (word : List Bool) : List Bool := pairFst (matchContext word)
private abbrev matchRecord (word : List Bool) : List Bool := pairSnd (matchFields word)
private abbrev matchStart (word : List Bool) : List Bool := pairSnd (pairSnd (matchContext word))
private abbrev matchRequested (word : List Bool) : List Bool := pairFst (pairSnd (matchContext
  word))
private abbrev matchPivot (word : List Bool) : List Bool := pairFst (matchFields word)

private theorem matchSource_mem_FP : matchSource ∈ FP :=
  mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP) pairFst_mem_FP

/-- The two endpoint requests share all their fields except the last digit selector. -/
def tableEndpointBase (input : List Bool) (start polynomial root : ℕ) : List Bool :=
  tableEndpointPrefix input ++ pair start.bits (pair polynomial.bits (pair root.bits []))

private abbrev matchPrefix (word : List Bool) : List Bool :=
  tableEndpointPrefix (matchSource word) ++ pair (matchStart word)
    (pair (pairFst ((matchRecord word).drop 1)) (pair (pairSnd ((matchRecord word).drop 1)) []))

private abbrev matchScale (b : Polynomial ℕ) (word : List Bool) : ℕ :=
  endpointMachineSpacing b (endpointMachineSource (tableEndpointPrefix (matchSource word))) *
    (Nat.fromBitsLE (matchPivot word) + 1) * Nat.fromBitsLE (matchRequested word)

/-- The selected one-bit entry returns immediately. An endpoint entry runs its first digit read. -/
def tableSelectedAction (b : Polynomial ℕ) (word : List Bool) : List Bool :=
  if (matchRecord word)[0]?.getD false then
    true :: false :: tableWorkerFrame (matchSource word) (matchPrefix word)
      (Nat.fromBitsLE (pairFst word)) (matchScale b word) false false
  else [false, false, (matchRecord word)[1]?.getD false]

private theorem matchPrefix_mem_FP : matchPrefix ∈ FP := by
  let context := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  let fields := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  let record := mem_FP_comp fields pairSnd_mem_FP
  let header := mem_FP_comp (g := tableEndpointPrefix) matchSource_mem_FP tableEndpointPrefix_mem_FP
  let rest := mem_FP_comp context pairSnd_mem_FP
  let start := mem_FP_comp rest pairSnd_mem_FP
  let params := drop_mem_FP record (.const 1)
  let indices := mem_FP_pair (mem_FP_comp params pairFst_mem_FP)
    (mem_FP_pair (mem_FP_comp params pairSnd_mem_FP) (constFn_mem_FP []))
  exact Cobham.appendFn_mem_FP header (mem_FP_pair start indices)

private theorem matchScale_directory (b : Polynomial ℕ) : DirectoryNat (matchScale b) := by
  let context := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  let fields := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  let header := mem_FP_comp (g := tableEndpointPrefix) matchSource_mem_FP tableEndpointPrefix_mem_FP
  let rest := mem_FP_comp context pairSnd_mem_FP
  let spacing := DirectoryNat.ofUnary ((endpointMachineSpacing_unary b).comp
    (mem_FP_comp header endpointMachineSource_mem_FP))
  let pivot := (DirectoryNat.read (mem_FP_comp fields pairFst_mem_FP)).add (.constant 1)
  exact (spacing.mul pivot).mul (DirectoryNat.read (mem_FP_comp rest pairFst_mem_FP))

attribute [local irreducible] endpointMachineSource endpointMachineSpacing tableEndpointPrefix
  tableWorkerFrame in
/-- Construct the selected endpoint's first request using only binary fields. -/
theorem tableSelectedAction_mem_FP (b : Polynomial ℕ) : tableSelectedAction b ∈ FP := by
  have record : matchRecord ∈ FP := mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP)
    pairSnd_mem_FP
  have worker : (fun word => tableWorkerFrame (matchSource word) (matchPrefix word)
      (Nat.fromBitsLE (pairFst word)) (matchScale b word) false false) ∈ FP := by
    simpa only [decide_false] using tableWorkerFrame_mem_FP matchSource_mem_FP matchPrefix_mem_FP
      (.read pairFst_mem_FP) (matchScale_directory b) (FPPred.const False) (FPPred.const False)
  exact FPPred.ite_mem_FP (FPPred.getBit record (.const 0))
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true, false]) worker)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false, false]) (getBit_mem_FP record (.const 1)))

/-- The number of input symbols plus one is a sufficient upper bound on the recursion depth. -/
def tableProgramBoot (input : List Bool) : List Bool :=
  true :: tableScanFrame input (input.length + 1) (tableMachineDigit input)

/-- Initialization preserves the shared input and does not allocate a full table. -/
theorem tableProgramBoot_mem_FP : tableProgramBoot ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [true])
    (tableScanFrame_mem_FP id_mem_FP (.ofUnary ((UnaryFn.length id_mem_FP).add (.const 1)))
      tableMachineDigit_directory)

/-- A scan and its subroutine share a stack rank. Each query opens an earlier scan and resumes with
its membership bit. -/
def tableProgram (b : Polynomial ℕ) (endpoint : OracleRecordProgram) : RecordWordProgram where
  boot := tableProgramBoot
  action frame :=
    if frame[0]?.getD false then
      packedOracleWorkerAction endpoint tableWorkerUsable tableWorkerEarlier tableWorkerFinish frame
    else tableScanAction (tableSelectedAction b) frame
  index := tableMachineRecordIndex
  resume := packedOracleWorkerResume endpoint

/-- A scan frame invokes the deterministic record lookup. -/
theorem tableProgram_scanAction (b : Polynomial ℕ) (endpoint : OracleRecordProgram)
    (input stream : List Bool) (remaining requested start : ℕ) :
    let frame := tableCursorFrame input remaining requested start stream
    (tableProgram b endpoint).action frame = tableScanAction (tableSelectedAction b) frame := by
  intro frame
  have tag : frame[0]?.getD false = false := rfl
  simp only [tableProgram, tag, Bool.false_eq_true, ite_false]

/-- The dispatcher reads the rank from the common cursor delimiter. -/
theorem tableProgram_index (b : Polynomial ℕ) (endpoint : OracleRecordProgram) :
    (tableProgram b endpoint).index = tableMachineRecordIndex := rfl

/-- The cursor frame's rank is its saved recursion bound. -/
theorem tableProgram_scanRank (b : Polynomial ℕ) (endpoint : OracleRecordProgram)
    (input stream : List Bool) (remaining requested start : ℕ) :
    (tableProgram b endpoint).controller.index
      (tableCursorFrame input remaining requested start stream) = remaining := by
  simp only [RecordWordProgram.controller, tableProgram_index, tableCursorFrame,
    tableMachineRecordIndex_spec, Nat.fromBitsLE_bits]

/-- The record driver is polynomial-time between recursive membership calls. -/
theorem tableProgram_mem_FP (b : Polynomial ℕ) (endpoint : OracleRecordProgram)
    (request : endpoint.request ∈ FP) (boot : endpoint.stepOnFalse.boot ∈ FP)
    (no : endpoint.stepOnFalse.action ∈ FP) (yes : endpoint.actionOnTrue ∈ FP)
    (index : endpoint.stepOnFalse.index ∈ FP) (resume : endpoint.stepOnFalse.resume ∈ FP) :
    (tableProgram b endpoint).boot ∈ FP ∧ (tableProgram b endpoint).action ∈ FP ∧
      (tableProgram b endpoint).index ∈ FP ∧ (tableProgram b endpoint).resume ∈ FP := by
  have hno := endpoint.packedAdvance_mem_FP false boot no yes index resume
  have hyes := endpoint.packedAdvance_mem_FP true boot no yes index resume
  exact ⟨tableProgramBoot_mem_FP, FPPred.ite_mem_FP (FPPred.getBit id_mem_FP (.const 0))
    (packedOracleWorkerAction_mem_FP endpoint request hno tableWorkerUsable_pred
      tableWorkerEarlier_mem_FP
      tableWorkerFinish_mem_FP) (tableScanAction_mem_FP (tableSelectedAction_mem_FP b)),
    tableMachineRecordIndex_mem_FP, packedOracleWorkerResume_mem_FP endpoint hyes hno⟩

/-- A literal entry supplies the bit stored in the description. -/
theorem tableSelectedAction_bit (b : Polynomial ℕ) (input : List Bool)
    (remaining requested start pivot : ℕ) (bit : Bool) :
    tableSelectedAction b (pair remaining.bits (pair (tableScanContext input requested start)
      (pair pivot.bits (TargetAdvanceRecord.bit bit).code))) = (RecordAction.answer bit).code id
        := by
  simp only [tableSelectedAction, tableScanContext, matchRecord, matchFields,
    TargetAdvanceRecord.code, pairFst_pair,
    pairSnd_pair, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Bool.false_eq_true, ite_false, RecordAction.code]

/-- An endpoint entry uses the first minimizing coordinate and the requested one-based place. -/
theorem tableSelectedAction_endpoint (b : Polynomial ℕ) (input : List Bool)
    (remaining requested start pivot polynomial root spacing : ℕ)
    (h : endpointMachineSpacing b (endpointMachineSource (tableEndpointPrefix input)) = spacing) :
    tableSelectedAction b (pair remaining.bits (pair (tableScanContext input requested start)
      (pair pivot.bits (TargetAdvanceRecord.endpoint polynomial root).code))) =
      (RecordAction.next (tableWorkerFrame input (tableEndpointBase input start polynomial root)
        remaining (spacing * (pivot + 1) * requested) false false)).code id := by
  simp only [tableSelectedAction, tableScanContext, matchSource, matchPrefix, matchRecord,
    matchStart,
    matchRequested, matchPivot, matchFields, matchContext, matchScale,
    TargetAdvanceRecord.code, tableEndpointBase,
    pairFst_pair, pairSnd_pair, List.getElem?_cons_zero, Option.getD_some,
    List.drop_succ_cons, List.drop_zero, Nat.fromBitsLE_bits, ite_true, h, RecordAction.code, id_eq]

local notation "d[" n "]" => (2 * (n * n))

/-- The stored start in the endpoint request agrees with the selected block. -/
theorem tableEndpointBase_index {n L ell : ℕ} (u v w : Equiv.Perm (Fin n))
    (chart : TargetChart n) (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
    (entries : List TargetAdvanceRecord) (r : Fin (2 ^ ell)) (start polynomial root : ℕ) :
    let input := encodeTableBit n (targetTableDescription ![u, v, w] chart m entries) r
    endpointMachineIndex 0 (tableEndpointBase input start polynomial root) = start := by
  intro input
  have eq : tableEndpointBase input start polynomial root =
      pair (unaryList n) (pair L.bits (pair (fixedPermutationBits ![u, v, w]) (pair
        (tableChartCode chart) (pair (targetBinCode m) (pair start.bits
          (pair polynomial.bits (pair root.bits []))))))) := by
    dsimp only [tableEndpointBase, input]
    rw [tableEndpointPrefix_fields]
    simp only [pair, List.append_nil, List.append_assoc]
  rw [eq, endpointMachineIndex_zero]

/-- The two generated bit requests are the canonical EndpointBit inputs. -/
theorem tableEndpointBase_request {n L ell : ℕ} (u v w : Equiv.Perm (Fin n))
    (chart : TargetChart n) (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
    (entries : List TargetAdvanceRecord) (r : Fin (2 ^ ell)) (start polynomial root scale : ℕ)
    (second : Bool) :
    let input := encodeTableBit n (targetTableDescription ![u, v, w] chart m entries) r
    tableEndpointRequest (tableEndpointBase input start polynomial root) scale second =
      encodeEndpointBit u v w chart m start polynomial root (.digit ((scale + second.toNat : ℕ) :
        ℤ)) := by
  intro input
  rw [tableEndpointRequest_eq, tableEndpointBase]
  simpa only [input, pair, List.append_nil, List.append_assoc] using
    tableEndpointPrefix_append u v w chart m entries r start polynomial root
      (.digit ((scale + second.toNat : ℕ) : ℤ))

end Sandwich
