import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.ClockedExpansion
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padded.Reply

/-! # Use the expanded shape in the exact indexed connection directory -/

namespace RelativizedClasses

open Complexity Complexity.TM

namespace ClockedDirectoryMachines

variable {family : List Bool → LayerSchedule} {h : LayerDirectory family}
  {power : ℕ} {geometry : List Bool → ℕ}

/-- Parse once, expand the geometry, and prepare the usual compact descriptor. -/
theorem setup_between (m : ClockedDirectoryMachines h power geometry) (raw : List Bool)
    (query : Option (List Bool × List Bool)) (cap : ℕ)
    (parseTime : 32 * ((pair raw (directoryQueryWord query)).length + 1) ≤ cap)
    (expandCost : m.GeometryBudget raw cap)
    (fields : ∀ i, (paddedDirectoryField h i).cost (clockedDirectoryShape geometry raw) cap) :
    let packet := pair raw (directoryQueryWord query)
    ∃ finish, WorkspaceBetween m.setup (initialMachineTapes m.count packet) finish
        packet.length (4 * cap + 5) ∧
      RegisterFrameReady finish packet.length cap ∧
      m.inner.Prepared (finish.atSlots m.innerSlots) (clockedDirectoryShape geometry raw)
        query := by
  let packet := pair raw (directoryQueryWord query)
  let parsed : MachineTapes 4 :=
    ⟨registerWord packet, fun i => registerWord (directoryFields raw query i), parkedBlank⟩
  let entry := parsed.embed m.parseSlots (fun _ => parkedBlank)
  have rawRun := initializeDirectory_between m.parseSlots raw query
  have ready : RegisterFrameReady entry packet.length cap := rawRun.2.mono parseTime
  have rawHere (i : Fin 4) : entry.work (m.parseSlots i) = registerWord (directoryFields
    raw query i) :=
    MachineTapes.embed_at _ _ _ _
  have shape : entry.work m.raw = registerWord raw := by
    rw [← m.parseSlots_zero]
    exact rawHere 0
  have empty (i : Fin m.count) (unused : ∀ j, (m.parseSlots j).val ≠ i.val) :
      entry.work i = parkedBlank := by
    apply MachineTapes.embed_outside
    rintro ⟨j, e⟩
    exact unused j (congrArg Fin.val e)
  have fresh (i : Fin m.count) (later : m.inner.count < i.val) : entry.work i = parkedBlank := by
    apply empty
    intro j
    rw [m.parseSlots_val]
    split
    · omega
    · have jLt := j.isLt
      have base := (m.inner.parsed 3).isLt
      change 3 < m.inner.count at base
      omega
  have shapeBlank : entry.work (m.innerSlots (m.inner.parsed 0)) = parkedBlank := by
    apply empty
    intro j
    rw [m.parseSlots_val]
    change (if j = 0 then m.inner.count else j.val) ≠ 0
    by_cases zero : j = 0
    · have positive := (m.inner.parsed 0).isLt
      change 0 < m.inner.count at positive
      rw [ite_eq_left zero]
      omega
    · rw [ite_eq_right zero]
      exact fun eq => zero (Fin.ext eq)
  obtain ⟨expanded, run, settled, wrote, kept⟩ :=
    m.expand_between raw entry ready shape fresh shapeBlank expandCost
  let internal := clockedDirectoryShape geometry raw
  have parsedAt (i : Fin 4) :
      (expanded.atSlots m.innerSlots).work (m.inner.parsed i) =
        registerWord (directoryFields internal query i) := by
    change expanded.work (m.innerSlots (m.inner.parsed i)) = _
    by_cases hi : i = 0
    · subst i
      exact wrote
    · have address : (m.inner.parsed i).val ≠ 0 := by
        change 0 + i.val ≠ 0
        intro eq
        exact hi (Fin.ext (by omega))
      rw [kept _ address, ← m.parseSlots_nonzero i hi, rawHere]
      cases query <;> fin_cases i <;> first | exact False.elim (hi rfl) | rfl
  have unassigned (i : Fin m.inner.count) (later : 4 ≤ i.val) :
      (expanded.atSlots m.innerSlots).work i = parkedBlank := by
    change expanded.work (m.innerSlots i) = _
    rw [kept _ (by omega)]
    apply empty
    intro j
    rw [m.parseSlots_val]
    simp only [tapeSlice_val, Nat.zero_add]
    have high := i.isLt
    have low := j.isLt
    split <;> omega
  obtain ⟨filled, fill, filledReady, prepared⟩ :=
    m.inner.fillFields_between internal query (expanded.atSlots m.innerSlots) (settled.atSlots _)
      parsedAt unassigned fields
  let finish := filled.embed m.innerSlots expanded.work
  have readyFinish := filledReady.embed settled m.innerSlots
  have place : (finish.atSlots m.innerSlots) = filled := by
    exact MachineTapes.ext_work (a := finish.atSlots m.innerSlots) (b := filled) rfl
      (fun i => MachineTapes.embed_at _ _ _ i) rfl
  change 32 * (packet.length + 1) ≤ cap at parseTime
  have start := (rawRun.1.mono (by omega : 32 * (packet.length + 1) ≤ 4 * cap + 5)).seq_parked
    (by omega) ((initialMachineTapes_markers m.count packet).cfg _) ready.parked run
  have joined := start.seq_parked (by omega)
    ((initialMachineTapes_markers m.count packet).cfg _) settled.parked (fill.onSlots settled
      (by omega))
  refine ⟨finish, joined, readyFinish, ?_⟩
  rwa [place]

/-- The indexed response runs unchanged on the internal shape and the original query coordinates. -/
theorem reply (m : ClockedDirectoryMachines h power geometry) (raw : List Bool)
    (query : ParallelDescriptionQuery
      (directoryPaddedSchedule family power (clockedDirectoryShape geometry raw)).circuit)
    {inputLength cap : ℕ} (first : MachineTapes m.count)
    (ready : RegisterFrameReady first inputLength cap)
    (prepared : m.inner.Prepared (first.atSlots m.innerSlots)
      (clockedDirectoryShape geometry raw) (paddedQueryFields query))
    (budget : m.inner.Budget (clockedDirectoryShape geometry raw) cap) :
    ∃ finish, WorkspaceBetween m.response first finish inputLength (4 * cap + 8) ∧
      finish.output.HasOutput query.answer := by
  obtain ⟨finish, writes, answer⟩ := m.inner.reply (clockedDirectoryShape geometry raw)
    query (first.atSlots m.innerSlots) (ready.atSlots _) prepared budget
  exact ⟨finish.embed m.innerSlots first.work, writes.onSlots ready (by omega), answer⟩

end ClockedDirectoryMachines

end RelativizedClasses
