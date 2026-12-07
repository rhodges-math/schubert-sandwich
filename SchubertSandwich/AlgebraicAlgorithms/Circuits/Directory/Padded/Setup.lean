import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padded.Layout

/-! # Parse a widened request and prepare only the compact shape fields -/

namespace RelativizedClasses

open Complexity Complexity.TM

namespace PaddedDirectoryMachines

variable {family : List Bool → LayerSchedule} {h : LayerDirectory family} {power : ℕ}

/-- The shape writer reads the original, unmodified shape. -/
theorem fieldSource (m : PaddedDirectoryMachines h power) : m.fieldSlots 0 = m.parsed 0 := rfl

private theorem fieldPastRaw (m : PaddedDirectoryMachines h power) (i : Fin m.fieldCount)
    (different : i ≠ 0) : 4 ≤ (m.fieldSlots i).val := by
  have later : 1 ≤ i.val := by
    by_contra! small
    exact different (Fin.ext (by change i.val = 0; omega))
  rw [borrowTapes_scratch _ _ _ _ later]
  omega

private theorem fieldBeforeBranch (m : PaddedDirectoryMachines h power) (i : Fin m.fieldCount) :
    (m.fieldSlots i).val < m.commonCount := by
  by_cases first : i = 0
  · rw [first, m.fieldSource]
    change 0 < 4 + (m.fieldCount - 1)
    omega
  · have above : 1 ≤ i.val := by
      by_contra! low
      exact first (Fin.ext (by change i.val = 0; omega))
    rw [borrowTapes_scratch _ _ _ _ above]
    have before := i.isLt
    unfold commonCount
    omega

/-- Four raw words and five short computed fields survive preparation. -/
structure Prepared (m : PaddedDirectoryMachines h power) (frame : MachineTapes m.count)
    (shape : List Bool) (query : Option (List Bool × List Bool)) : Prop where
  /-- The raw data remain exactly the typed directory packet fields. -/
  raw : ∀ i, frame.work (m.parsed i) = registerWord (directoryFields shape query i)
  /-- The compact summary has the counts, cutoff and fixed tag bit. -/
  fields : ∀ i, frame.work (m.field i) = registerWord (paddedDirectoryFieldWord family shape i)
  /-- Neither response's private workspace has started. -/
  blank : ∀ i, m.commonCount ≤ i.val → frame.work i = parkedBlank

/-- Produce the compact directory fields from already parked raw words. -/
noncomputable def fillFieldsTM (m : PaddedDirectoryMachines h power) : TM m.count :=
  embedWorkTM (fieldSetupTM (reservedFieldPlan (by decide : 5 ≤ 5)
    (paddedDirectoryField h) m.blockFit)) m.fieldSlots

/-- The original input tape may differ from the virtual shape packet. -/
theorem fillFields_between (m : PaddedDirectoryMachines h power) (shape : List Bool)
    (query : Option (List Bool × List Bool)) {inputLength cap : ℕ}
    (raw : MachineTapes m.count) (ready : RegisterFrameReady raw inputLength cap)
    (rawHere : ∀ i, raw.work (m.parsed i) = registerWord (directoryFields shape query i))
    (afterRaw : ∀ (i : Fin m.count), 4 ≤ i.val → raw.work i = parkedBlank)
    (fields : ∀ i, (paddedDirectoryField h i).cost shape cap) :
    ∃ finish, WorkspaceBetween m.fillFieldsTM raw finish inputLength (4 * cap + 5) ∧
      RegisterFrameReady finish inputLength cap ∧ m.Prepared finish shape query := by
  let first := raw.atSlots m.fieldSlots
  have start : first.work 0 = registerWord shape := by
    change raw.work (m.fieldSlots 0) = _
    rw [m.fieldSource]
    exact rawHere 0
  obtain ⟨installed, populate, installedReady, _, values, _, preserveShape⟩ :=
    reservedFieldPlan_between (by decide : 5 ≤ 5) (paddedDirectoryField h) m.blockFit first shape
      (ready.atSlots _) start (fun i diff => afterRaw _ (m.fieldPastRaw i diff)) fields
  let finish := installed.embed m.fieldSlots raw.work
  have finishReady := installedReady.embed ready m.fieldSlots
  have preserved (i : Fin 4) (apart : i ≠ 0) : (m.parsed i) ∉ Set.range m.fieldSlots := by
    rintro ⟨j, equal⟩
    by_cases jzero : j = 0
    · subst j
      rw [m.fieldSource] at equal
      exact apart (m.parsed.injective equal.symm)
    · have later := m.fieldPastRaw j jzero
      rw [equal] at later
      change 4 ≤ 0 + i.val at later
      have high := i.isLt
      omega
  have installedRaw (i : Fin 4) : finish.work (m.parsed i) = registerWord (directoryFields
    shape query i) := by
    by_cases same : i = 0
    · subst i
      rw [← m.fieldSource, MachineTapes.embed_at]
      exact preserveShape.trans start
    · exact (MachineTapes.embed_outside _ _ _ (preserved i same)).trans (rawHere i)
  have installedFields (i : Fin 5) : finish.work (m.field i) =
      registerWord (paddedDirectoryFieldWord family shape i) :=
    (MachineTapes.embed_at _ _ _ _).trans ((values i).trans
      (congrArg registerWord (paddedDirectoryField_output h shape i)))
  have untouched (i : Fin m.count) (late : m.commonCount ≤ i.val) : finish.work i
    = parkedBlank := by
    have outside : i ∉ Set.range m.fieldSlots := by
      rintro ⟨j, eq⟩
      have before := m.fieldBeforeBranch j
      rw [eq] at before
      omega
    exact (MachineTapes.embed_outside _ _ _ outside).trans
      (afterRaw _ (by unfold commonCount at late; omega))
  exact ⟨finish, populate.onSlots ready (by omega), finishReady, installedRaw, installedFields,
    untouched⟩

end PaddedDirectoryMachines

end RelativizedClasses
