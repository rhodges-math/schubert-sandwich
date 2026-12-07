import SchubertSandwich.Paper.ConditionalEndpointBit
import SchubertSandwich.Paper.ConditionalTableRecursion
import SchubertSandwich.Paper.ConditionalTableStackGrowth

/-! # The table readout of Lemma 6.34 and the circuit step of Lemma 6.6 -/

namespace Sandwich

open Complexity Encodings RelativizedClasses Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

private def TableEndpointDriver :=
  { p : OracleRecordProgram // p.stepOnFalse.boot ∈ FP ∧ p.stepOnFalse.action ∈ FP ∧
    p.actionOnTrue ∈ FP ∧ p.stepOnFalse.index ∈ FP ∧ p.stepOnFalse.resume ∈ FP ∧ p.request ∈ FP }

private theorem tableEndpointDriver_exists (b : Polynomial ℕ) :
    ∃ p : TableEndpointDriver, EndpointReadout b p.val.PackedDecidesWithin tableDigitRequest := by
  obtain ⟨p, hboot, hno, hyes, hindex, hresume, hrequest, hread⟩ :=
    (conditionalEndpointBit_and_packed b).2
  exact ⟨⟨p, hboot, hno, hyes, hindex, hresume, hrequest⟩, hread⟩

private theorem tableProgram_read {n ell : ℕ} (hn : 2 ≤ n)
    (b : Polynomial ℕ) (op : OracleRecordProgram) (u v w : Equiv.Perm (Fin n))
    (a : Fin (2 ^ ell) → Bool) (chart : TargetChart n)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] (2 ^ ell) + 1))
    (entries : List TargetAdvanceRecord) (r : Fin (2 ^ ell))
    (advicePower spacingPower endpointPower : ℕ) :
    let N := n + ell
    let L := 2 ^ ell
    let bins := fun i => (m i).val
    let desc := targetTableDescription ![u, v, w] chart m entries
    let input := encodeTableBit n desc r
    let program := tableProgram b op
    let e := max 1 (max advicePower (max spacingPower endpointPower))
    TargetTableEntriesFrom L bins 1 entries →
    TargetRecordSchedule L bins entries →
    (∀ i : Fin entries.length,
      TargetTableRecordReads op.PackedDecidesWithin (N ^ endpointPower) (b.eval n)
        ((targetStarts L bins).getD i.val 0) u v w chart m a (entries.get i)) →
    desc.length ≤ N ^ advicePower →
    (b.eval n).size ≤ N ^ spacingPower →
    ∃ frame, program.boot input = true :: frame ∧
      RecordEvaluates program.controller frame (a r) ∧ ∀ time,
        ((program.controller.advance^[time] (.running frame [])).code id).length ≤ N ^ (2 * e +
          16) := by
  intro N L bins desc input program e hentries schedule record descFit spacingFit
  let remaining := input.length + 1
  let width := tableFrameBudget input ell (b.eval n) (N ^ endpointPower)
  let frame := tableScanFrame input remaining (r.val + 1)
  have hlength := tableMachineStream_length_le u v w chart m entries r
  have hcount := (tableEntries_count_le entries).trans hlength
  have scanFits remaining' (hrem : remaining' ≤ remaining) requested (hr : requested ≤ L)
      start (hs : start ≤ L) stream
      (hstream : stream.length ≤ (entries.flatMap TargetAdvanceRecord.tableCode).length) :=
    tableCursorFrame_fits input stream (b.eval n) (N ^ endpointPower) remaining' requested start
      hrem hr hs (hstream.trans hlength)
  have workerFits remaining' (hrem : remaining' ≤ remaining) requested (hr : requested ≤ L)
      start (hs : start ≤ L) polynomial root
      (stored : TargetAdvanceRecord.endpoint polynomial root ∈ entries) pivot mode previous word
      (hword : word.length ≤ max 2 (N ^ endpointPower)) :=
    tableWorkerFrame_fits u v w chart m entries r remaining' requested start polynomial root
      (b.eval n) (N ^ endpointPower) pivot mode previous word hrem hr hs stored hword
  have run : RecordEvaluatesWithin (controller := program.controller) id width frame (a r) :=
    tableProgram_recursion hn b op u v w chart a m entries r (N ^ endpointPower) width hentries
      schedule record scanFits workerFits hcount
  have boot : program.boot input = true :: frame := by
    simp only [program, tableProgram, tableProgramBoot, frame, tableMachineDigit_spec, remaining,
      input]
  have rank : program.controller.index frame < (input.length + 2) * 1 := by
    unfold frame tableScanFrame program
    rw [tableProgram_scanRank, Nat.mul_one]
    exact Nat.lt_succ_self _
  refine ⟨frame, boot, run.evaluates, fun time => (run.stack_length rank time).trans ?_⟩
  simpa only [Nat.one_mul, Nat.add_assoc] using
    tableStack_power hn desc r (b.eval n) descFit (endpointPower := endpointPower) spacingFit

/-- Lemma 6.34. The deterministic TableBit algorithm uses polynomial space on the description
whose entries select rounded endpoints or literal bits. -/
theorem conditionalTableBit : TargetTableBit := by
  obtain ⟨k, count, _, driver, endpointPower, describes⟩ :=
    targetTableDescription_exists tableEndpointDriver_exists
  let b := targetRadixPolynomialNat k
  let advicePower := max 4 (endpointPower + 7) + (160 * count + 100)
  obtain ⟨spacingPower, spacingFit⟩ := tableSpacing_power b
  let spacePower := 2 * max 1 (max advicePower (max spacingPower endpointPower)) + 16
  obtain ⟨hboot, hno, hyes, hindex, hresume, hrequest⟩ := driver.property
  obtain ⟨boot, action, index, resume⟩ :=
    tableProgram_mem_FP b driver.val hrequest hboot hno hyes hindex hresume
  refine ⟨b, tableProgram b driver.val, advicePower, spacePower, boot, action, index, resume,
    fun n _ => targetRadixPolynomial_spacingBox k n, ?_⟩
  intro n ell hn he a
  dsimp only
  rintro ⟨u, v, w, bal, near⟩
  obtain ⟨chart, m, entries, hentries, schedule, record, bound⟩ :=
    describes hn he a u v w bal near
  have fit := bound.trans (tableDescription_bound_power hn he count endpointPower)
  refine ⟨targetTableDescription ![u, v, w] chart m entries, fit, fun r => ?_⟩
  exact tableProgram_read hn b driver.val u v w a chart m entries r advicePower spacingPower
    endpointPower hentries schedule record fit (spacingFit (by omega) (Nat.le_add_right _ _))

/-- The circuit step of Lemma 6.6 gives a small space-complete oracle circuit for the truth table
when its target is near an exceptional value. -/
theorem targetDecoderCircuit_spec : TargetDecoderCircuit :=
  conditionalIndex_of_tableBit conditionalTableBit

end Sandwich
