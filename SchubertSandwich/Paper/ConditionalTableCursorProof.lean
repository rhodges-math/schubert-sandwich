import SchubertSandwich.Paper.ConditionalTableProgram
import SchubertSandwich.Paper.ConditionalDecoder.TargetMachineScoreReadback
import SchubertSandwich.Paper.ConditionalDecoder.TargetRecordScan
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BoundedRecordEvaluation

/-! # The physical record scan agrees with the mathematical block lookup -/

namespace Sandwich

open Complexity RelativizedClasses

local notation "d[" n "]" => (2 * (n * n))

private theorem recordScan_offset_le {d L requested : ℕ} (bins : Fin d → ℕ)
    {fuel start offset selected index : ℕ}
    (scan : targetRecordScan L bins requested fuel start offset = some (selected, index)) :
    offset ≤ index := by
  induction fuel generalizing start offset with
  | zero => cases scan
  | succ fuel ih =>
    unfold targetRecordScan at scan
    split at scan
    · cases scan
    dsimp only at scan
    split at scan
    · exact (congrArg Prod.snd (Option.some.inj scan)).le
    · exact (Nat.le_succ _).trans (ih scan)

attribute [local irreducible] tableProgram tableCursorFrame tableScanAction tableSelectedAction
  endpointMachineSource tableEndpointPrefix targetMachineScoreRead in
/-- The scan's saved suffix and cursor keep the frame within its given width
and lead to the entry selected by the ordered schedule. -/
theorem tableCursor_evaluates {n L : ℕ} (hd : 2 ≤ d[n])
    (u v w : Equiv.Perm (Fin n)) (chart : TargetChart n)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)) (input : List Bool)
    (source : endpointMachineSource (tableEndpointPrefix input) =
      targetDecoderMachineWord n L (targetDecoderAdvice ![u, v, w] chart.normalizedSigns m []) [])
    (b : Polynomial ℕ) (op : OracleRecordProgram) (remaining requested budget selected index : ℕ)
    (answer : Bool) :
    let bins := fun i => (m i).val
    let program := tableProgram b op
    let eval := RecordEvaluatesWithin (controller := program.controller) id budget
    let frame := fun start stream => tableCursorFrame input remaining requested start stream
    ∀ (entries : List TargetAdvanceRecord) (start offset : ℕ),
      TargetTableEntriesFrom L bins start entries →
      targetRecordScan L bins requested entries.length start offset = some (selected, index) →
      (∀ s ≤ L, ∀ stream : List Bool,
        stream.length ≤ (entries.flatMap TargetAdvanceRecord.tableCode).length → (frame s
          stream).length ≤ budget) →
      (∀ entry, entries[index - offset]? = some entry →
        ∀ pivot ∈ (targetScoreOrder bins selected).head?,
          let action := RecordAction.decode (tableSelectedAction b
            (pair remaining.bits (pair (tableScanContext input requested selected)
              (pair pivot.val.bits entry.code))))
          match action with
          | .answer bit => bit = answer
          | .next after => program.controller.index after = remaining ∧ eval after answer
          | .request _ _ => False) →
      eval (frame start (entries.flatMap TargetAdvanceRecord.tableCode)) answer := by
  intro bins program eval frame entries
  have ⟨rank, len, _, _⟩ := targetMachineInput_fields n L
    (targetDecoderAdvice ![u, v, w] chart.normalizedSigns m []) []
  have size : targetMachineDimension (endpointMachineSource (tableEndpointPrefix input)) = d[n] :=
    by
    rw [source, targetMachineDimension, rank]
  have length : targetMachineLengthWord (endpointMachineSource (tableEndpointPrefix input)) =
    L.bits := by
    rwa [source]
  induction entries with
  | nil =>
    intro _ _ _ scan
    cases scan
  | cons entry entries ih =>
    intro start offset schedule scan charge hit
    let gap := targetScoreGap bins start
    let next := start + targetAdvanceLength d[n] L start gap
    obtain ⟨valid, format, tail⟩ := schedule
    obtain ⟨pivot, hp, hscore⟩ := targetMachineScoreRead_spec hd ![u, v, w] chart.normalizedSigns m
      [] [] start valid
    have score : targetMachineScoreRead (endpointMachineSource (tableEndpointPrefix input))
      start.bits =
        pair pivot.val.bits gap.bits := by rwa [source]
    let stream := entries.flatMap TargetAdvanceRecord.tableCode
    let current := frame start (entry.tableCode ++ stream)
    have step : program.action current =
        if start ≤ requested ∧ requested < next then
          tableSelectedAction b (pair remaining.bits (pair (tableScanContext input requested start)
            (pair pivot.val.bits entry.code)))
        else (RecordAction.next (frame next stream)).code id := by
      change (tableProgram b op).action
        (tableCursorFrame input remaining requested start (entry.tableCode ++ stream)) = _
      rw [tableProgram_scanAction]
      exact tableCursorAction_spec _ _ _ _ _ _ _ _ _ _ _ size length score valid format
    have fits := charge start valid _ le_rfl
    change eval current answer
    simp only [List.length_cons, targetRecordScan.eq_2, not_lt_of_ge valid, ite_false] at scan
    by_cases present : start ≤ requested ∧ requested < next
    · rw [ite_eq_left present] at scan step
      have eq := Option.some.inj scan
      have hstart : start = selected := congrArg Prod.fst eq
      have hindex : offset = index := congrArg Prod.snd eq
      subst selected
      subst index
      have accepted := hit entry (by simp) pivot hp
      have decides : program.controller.localAction current =
          RecordAction.decode (program.action current) := rfl
      rw [← step] at accepted
      dsimp only at accepted
      generalize RecordAction.decode (program.action current) = decision at accepted decides
      cases decision with
      | answer bit =>
        subst answer
        exact .answer fits decides
      | next after =>
        have rank := tableProgram_scanRank b op input (entry.tableCode ++ stream) remaining
          requested start
        exact .next fits decides (accepted.1.trans rank.symm) accepted.2
      | request child save => exact accepted.elim
    · rw [ite_eq_right present] at scan step
      have upper : offset + 1 ≤ index := recordScan_offset_le bins scan
      have claim : eval (frame next stream) answer := by
        apply ih next (offset + 1) tail scan
        · intro s hs a h
          exact charge s hs a (h.trans (by simp))
        · intro e he j hj
          have he' : (entry :: entries)[index - offset]? = some e := by
            rw [show index - offset = (index - (offset + 1)) + 1 by omega, List.getElem?_cons_succ]
            exact he
          have h := hit e he' j hj
          exact h
      refine .next fits ?_ ?_ claim
      · change RecordAction.decode (program.action current) = _
        rw [step, RecordAction.decode_code]
      · exact (tableProgram_scanRank b op input stream remaining requested next).trans
          (tableProgram_scanRank b op input (entry.tableCode ++ stream) remaining requested
            start).symm

end Sandwich
