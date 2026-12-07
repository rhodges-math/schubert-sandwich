import SchubertSandwich.Paper.ConditionalTableCursorProof
import SchubertSandwich.Paper.ConditionalTableReplay
import SchubertSandwich.Paper.ConditionalTableRecordProof

/-! # TableBit recurses to strictly earlier blocks -/

namespace Sandwich

open Complexity RelativizedClasses CircuitIteration PackedOracleTransforms

local notation "d[" n "]" => (2 * (n * n))

private theorem tableMembership_read {L : ℕ} (s : ℕ) (a : Fin L → Bool) (address : List Bool)
    (inside : 1 ≤ Nat.fromBitsLE address.reverse ∧ Nat.fromBitsLE address.reverse < s ∧
      Nat.fromBitsLE address.reverse ≤ L) :
    packedReply (endpointPrefixOracle s a) address =
      a ⟨Nat.fromBitsLE address.reverse - 1, by omega⟩ := by
  classical
  have valid : address.isEmpty = false := by
    cases address with
    | nil =>
      have h : 1 ≤ (0 : ℕ) := inside.1
      omega
    | cons _ _ => rfl
  unfold packedReply
  rw [valid, Bool.not_false, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [endpointPrefixOracle_reply, dite_eq_left inside]

private theorem tableMembership_skip {L : ℕ} (s : ℕ) (a : Fin L → Bool) (address : List Bool)
    (outside : ¬(1 ≤ Nat.fromBitsLE address.reverse ∧ Nat.fromBitsLE address.reverse < s)) :
    packedReply (endpointPrefixOracle s a) address = false := by
  classical
  apply Bool.eq_false_iff.mpr
  intro positive
  change (!address.isEmpty && decide (Nat.fromBitsLE address.reverse ∈ endpointPrefixOracle s a)) =
    true at positive
  have member : Nat.fromBitsLE address.reverse ∈ endpointPrefixOracle s a := by
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp positive).2
  obtain ⟨i, hi, earlier, _⟩ := member
  exact outside ⟨by omega, earlier⟩

attribute [local irreducible] tableProgram tableWorkerUsable tableWorkerEarlier
  tableWorkerContext tableScanFrame tableCursorFrame in
private theorem tableWorker_reply {L : ℕ} (b : Polynomial ℕ) (op : OracleRecordProgram)
    (input header : List Bool) (a : Fin L → Bool) (start remaining scale budget : ℕ)
    (hs : start ≤ L) (hremaining : 0 < remaining) (hheader : endpointMachineIndex 0 header =
      start) :
    let program := tableProgram b op
    let eval := RecordEvaluatesWithin (controller := program.controller) id budget
    (∀ p (hp : 1 ≤ p ∧ p < start),
      eval (tableScanFrame input (remaining - 1) p) (a ⟨p - 1, by omega⟩)) →
    ∀ mode previous, let context := tableWorkerContext input header remaining scale mode previous
      ∀ address, let request := pair context address
      if tableWorkerUsable request then
        program.controller.index (tableWorkerEarlier request) < remaining ∧
          eval (tableWorkerEarlier request) (packedReply (endpointPrefixOracle start a) address)
      else packedReply (endpointPrefixOracle start a) address = false := by
  intro program eval earlier mode previous ctx address request
  let p := Nat.fromBitsLE address.reverse
  have usable : tableWorkerUsable request = decide (1 ≤ p ∧ p < start) := by
    dsimp only [request, ctx]
    rw [tableWorkerUsable_spec, hheader]
  by_cases h : 1 ≤ p ∧ p < start
  · rw [ite_eq_left (usable.trans (decide_eq_true h))]
    dsimp only [request, ctx]
    rw [tableWorkerEarlier_spec, tableMembership_read start a address ⟨h.1, h.2, h.2.le.trans hs⟩]
    refine ⟨?_, earlier p h⟩
    rw [tableScanFrame, tableProgram_scanRank]
    omega
  · have no := usable.trans (decide_eq_false h)
    have absent : tableWorkerUsable request ≠ true := fun yes => Bool.false_ne_true (no.symm.trans
      yes)
    rw [ite_eq_right absent]
    exact tableMembership_skip start a address h

attribute [local irreducible] tableProgram tableCursorFrame tableWorkerFrame tableWorkerUsable
  tableWorkerEarlier tableWorkerContext tableEndpointBase tableEndpointRequest in
/-- For an advised table, every request reads its advised block. Membership calls use the
same description but a strictly earlier block and a smaller stack index. -/
theorem tableProgram_recursion {n ell : ℕ} (hn : 2 ≤ n)
    (b : Polynomial ℕ) (op : OracleRecordProgram) (u v w : Equiv.Perm (Fin n))
    (chart : TargetChart n) (a : Fin (2 ^ ell) → Bool)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] (2 ^ ell) + 1))
    (entries : List TargetAdvanceRecord) (r : Fin (2 ^ ell)) (endpointSpace budget : ℕ) :
    let L := 2 ^ ell
    let bins := fun i => (m i).val
    let starts := targetStarts L bins
    let input := encodeTableBit n (targetTableDescription ![u, v, w] chart m entries) r
    let prog := tableProgram b op
    let eval := RecordEvaluatesWithin (controller := prog.controller) id budget
    let spacing := b.eval n
    TargetTableEntriesFrom L bins 1 entries →
    TargetRecordSchedule L bins entries →
    (∀ i : Fin entries.length,
      TargetTableRecordReads op.PackedDecidesWithin endpointSpace spacing
        (starts.getD i.val 0) u v w chart m a (entries.get i)) →
    (∀ remaining ≤ input.length + 1, ∀ requested ≤ L, ∀ start ≤ L, ∀ stream : List Bool,
      stream.length ≤ (entries.flatMap TargetAdvanceRecord.tableCode).length →
      (tableCursorFrame input remaining requested start stream).length ≤ budget) →
    (∀ remaining ≤ input.length + 1, ∀ requested ≤ L, ∀ start ≤ L,
      ∀ polynomial root, TargetAdvanceRecord.endpoint polynomial root ∈ entries →
      ∀ pivot : Fin d[n], ∀ mode previous, ∀ word : List Bool, word.length ≤ max 2 endpointSpace →
        let header := tableEndpointBase input start polynomial root
        let scale := spacing * (pivot.val + 1) * requested
        let context := tableWorkerContext input header remaining scale mode previous
        (phasedRecordFrame true false remaining (packedOracleWorkerPayload context word)).length ≤
          budget) →
    entries.length ≤ input.length →
    eval (tableScanFrame input (input.length + 1) (r.val + 1)) (a r) := by
  classical
  intro L bins starts input prog eval spacing schedule order correct scanFits workerFits count
  have hd : 2 ≤ d[n] := by nlinarith
  let stream := entries.flatMap TargetAdvanceRecord.tableCode
  have source := tableEndpointSource_spec hn u v w chart m entries r
  have spacingRead : endpointMachineSpacing b (endpointMachineSource (tableEndpointPrefix input)) =
      spacing := by
    rw [source, endpointMachineSpacing, (targetMachineInput_fields n L
      (targetDecoderAdvice ![u, v, w] chart.normalizedSigns m []) []).1]
  have reads (index : ℕ) : ∀ (requested : Fin L) (start remaining : ℕ),
      targetRecordScan L bins (requested.val + 1) entries.length 1 0 = some (start, index) →
      starts[index]? = some start →
      start ≤ requested.val + 1 →
      requested.val + 1 < start + targetAdvanceLength d[n] L start (targetScoreGap bins start) →
      index + 1 ≤ remaining → remaining ≤ input.length + 1 →
      eval (tableScanFrame input remaining (requested.val + 1)) (a requested) := by
    induction index using Nat.strong_induction_on with
    | h index ih =>
      intro requested start remaining found hStart first last enough within
      have hs : start ≤ L := first.trans (Nat.succ_le_of_lt requested.isLt)
      have hr : requested.val + 1 ≤ L := Nat.succ_le_of_lt requested.isLt
      obtain ⟨jlt, hj⟩ := List.getElem?_eq_some_iff.mp hStart
      let j : Fin entries.length := ⟨index, by rw [order.1]; exact jlt⟩
      have hstart : starts.getD j.val 0 = start := by
        rw [List.getD_eq_getElem _ _ jlt]
        exact hj
      have record := correct j
      rw [hstart] at record
      have raw : tableMachineRecords input = stream := tableMachineRecords_spec ![u, v, w] chart m
        entries r
      change eval (tableCursorFrame input remaining (requested.val + 1) 1 (tableMachineRecords
        input))
        (a requested)
      rw [raw]
      apply tableCursor_evaluates hd u v w chart m input source b op remaining (requested.val + 1)
        budget start index (a requested) entries 1 0 schedule found
        (fun s hs e he => scanFits remaining within _ hr s hs e he)
      intro entry same pivot hp
      have eq : entries.get j = entry := by
        simp only [Nat.sub_zero] at same
        exact (List.getElem?_eq_some_iff.mp same).2
      have mem : entry ∈ entries := eq ▸ List.get_mem _ j
      rw [eq] at record
      cases entry with
      | bit value =>
        rw [tableSelectedAction_bit, RecordAction.decode_code]
        have small := record.1
        have hstartEq : requested.val + 1 = start := by
          unfold targetAdvanceLength at last
          rw [ite_eq_left small] at last
          omega
        exact record.2 requested hstartEq
      | endpoint polynomial root =>
        rw [tableSelectedAction_endpoint b input remaining _ start pivot.val polynomial root spacing
          spacingRead, RecordAction.decode_code]
        let header := tableEndpointBase input start polynomial root
        let scale := spacing * (pivot.val + 1) * (requested.val + 1)
        obtain ⟨_, selected, hselected, recordRead⟩ := record
        have eq : selected = pivot := by
          simp only [Option.mem_def] at hp hselected
          exact Option.some.inj (hselected.symm.trans hp)
        subst selected
        obtain ⟨bit₀, bit₁, run₀, run₁, value⟩ := recordRead requested first last
        have run₀' : op.PackedDecidesWithin (endpointPrefixOracle start a)
            (tableEndpointRequest header scale false) bit₀ endpointSpace := by
          rw [tableEndpointBase_request u v w chart m entries r start polynomial root scale false]
          simpa only [Bool.toNat_false, Nat.add_zero, scale, targetCoordinateNumber] using run₀
        have run₁' : op.PackedDecidesWithin (endpointPrefixOracle start a)
            (tableEndpointRequest header scale true) bit₁ endpointSpace := by
          rw [tableEndpointBase_request u v w chart m entries r start polynomial root scale true]
          simpa only [Bool.toNat_true, Nat.cast_add, Nat.cast_one, scale, targetCoordinateNumber]
            using run₁
        constructor
        · simp only [RecordWordProgram.controller, tableProgram_index, tableWorkerFrame,
            tableMachineRecordIndex_spec, Nat.fromBitsLE_bits]
        rw [← value]
        apply tableWorker_twoReads b op (endpointPrefixOracle start a) input header remaining scale
          endpointSpace budget bit₀ bit₁ run₀' run₁'
        · exact workerFits remaining within _ hr start hs polynomial root mem pivot
        · refine tableWorker_reply b op input header a start remaining scale budget hs (by omega)
            (tableEndpointBase_index u v w chart m entries r start polynomial root) ?_
          intro p hp
          have pL : p ≤ L := hp.2.le.trans hs
          let earlier : Fin L := ⟨p - 1, by omega⟩
          have place : earlier.val + 1 = p := Nat.sub_add_cancel hp.1
          obtain ⟨s, idx, scan, idxLt, hid, _⟩ := targetRecordScan_earlier bins (by omega)
            hp.1 hp.2 entries order hStart
          obtain ⟨t, q, e, _, le, lt⟩ := targetRecordScan_spec bins (by omega) hp.1 pL entries order
          have teq : t = s := congrArg Prod.fst (Option.some.inj (e.symm.trans scan))
          subst t
          change eval (tableScanFrame input (remaining - 1) p) (a earlier)
          rw [← place]
          exact ih idx idxLt earlier s (remaining - 1) (by rw [place]; exact scan)
            hid (by rw [place]; exact le) (by rw [place]; exact lt) (by omega) (by omega)
  obtain ⟨s, i, scan, hstart, hlo, hhi⟩ := targetRecordScan_spec bins (by omega)
    (Nat.succ_pos r.val) (Nat.succ_le_of_lt r.isLt) entries order
  have inside : i < entries.length := by
    rw [order.1]
    exact (List.getElem?_eq_some_iff.mp hstart).1
  exact reads i r s (input.length + 1) scan hstart hlo hhi (by omega) le_rfl

end Sandwich
