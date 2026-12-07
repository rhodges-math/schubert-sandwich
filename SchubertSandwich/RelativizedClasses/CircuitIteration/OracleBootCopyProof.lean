import SchubertSandwich.RelativizedClasses.CircuitIteration.OracleBootRewind

/-! # Contracts for the short-header and capped-input passes -/

namespace RelativizedClasses.CircuitIteration.OracleBootLayout

open Complexity Complexity.TM

variable {query : List Bool → List Bool} {advance : Bool → List Bool → List Bool}
  {op : PackedOracleTransforms query advance} {bound : Polynomial ℕ}
  (s : OracleBootLayout op bound)

/-- The prefix pass leaves the header parked and rewinds the original read-only word. -/
theorem readHeader_run (rank len tail : List Bool) (peak : ℕ) (positive : 1 ≤ peak)
    (headFit : (pair rank (pair len [])).length + 1 ≤ peak) :
    let raw := pair rank (pair len tail)
    let header := pair rank (pair len [])
    let first := parkedMachineTapes s.count raw
    let last := first.setWork s.headerTape (registerWord header)
    WorkspaceBetween s.readHeader first last raw.length (2 * peak + 2) ∧ last.Parked ∧
      last.Markers ∧ last.RegistersFit peak := by
  intro raw header first last
  have park : first.Parked :=
    ⟨registerWord_parked _, fun _ => parked_parkedBlank, parked_parkedBlank⟩
  have marks : first.Markers :=
    ⟨registerWord_invariant _, fun _ => registerWord_invariant [], registerWord_invariant []⟩
  have fit₁ (state : (copyPairPrefixTM s.headerTape).Q) :
      (first.atState state).WithinDecisionSpace raw.length 1 := by
    exact ⟨⟨fun _ => le_rfl, by change 1 ≤ _; omega⟩, by change 1 ≤ 1 + 1; omega⟩
  let copied := first.copyPairExit s.headerTape header
  have run := copyPairPrefix_between s.headerTape first rank len tail 1 rfl park marks rfl
    (fit₁ _)
  have cells : (copied.work s.headerTape).cells = (registerWord header).cells := by
    change ((first.setWork s.headerTape _).work s.headerTape).cells = _
    rw [MachineTapes.setWork_at]
  have head : (copied.work s.headerTape).head = header.length + 1 := by
    change ((first.setWork s.headerTape _).work s.headerTape).head = _
    rw [MachineTapes.setWork_at]
  have copiedFit : copied.RegistersFit peak := by
    intro i
    by_cases same : i = s.headerTape
    · subst i
      change header.length + 1 ≤ peak at headFit
      refine ⟨head ▸ headFit, fun j hj => ?_⟩
      rw [cells]
      exact registerWord_blank_after (word := header) j (by omega)
    · have e : copied.work i = parkedBlank := MachineTapes.setWork_elsewhere first same _
      rw [e]
      exact ⟨positive, fun j hj => registerWord_blank_after (word := []) j (by simp; omega)⟩
  have copiedMarks := (show WorkspaceBetween (copyPairPrefixTM s.headerTape) first copied
    raw.length (1 + header.length) from run).markers marks
  have copiedPark : copied.Parked := by
    refine ⟨⟨by change 1 ≤ header.length + 1; omega, copiedMarks.1.2⟩, fun i => ?_, park.2.2⟩
    by_cases same : i = s.headerTape
    · subst i
      exact ⟨by rw [head]; omega, (copiedMarks.2.1 _).2⟩
    · change Parked ((first.setWork s.headerTape _).work i)
      rw [MachineTapes.setWork_elsewhere first same]
      exact parked_parkedBlank
  have rawLength : header.length ≤ raw.length := by
    simp only [raw, header, pair_length, List.length_nil]
    omega
  obtain ⟨rewind, donePark, doneMarks, doneFit⟩ := rewindCopiedInput_run s.headerTape copied raw
    header peak positive copiedPark copiedMarks copiedFit
    (by change header.length + 1 ≤ raw.length + 1; omega) rfl rfl cells
  have lastEq :
      ({ copied.setWork s.headerTape (registerWord header) with
        input := registerWord raw } : MachineTapes s.count) = last := by
    refine MachineTapes.ext_work rfl ?_ rfl
    intro i
    by_cases same : i = s.headerTape
    · subst i
      simp [copied, MachineTapes.copyPairExit, last]
    · simp only [copied, MachineTapes.copyPairExit, last, MachineTapes.setWork_elsewhere _ same]
  rw [lastEq] at rewind donePark doneMarks doneFit
  exact ⟨(run.mono (by omega)).seq_parked (by omega) (marks.cfg _) copiedPark rewind,
    donePark, doneMarks, doneFit⟩

/-- The second pass copies at most the unary quota and leaves the original input parked again. -/
theorem readCapped_run (first : MachineTapes s.count) (raw : List Bool) (cap peak : ℕ)
    (capFit : cap + 1 ≤ peak) (parked : first.Parked) (markers : first.Markers)
    (fits : first.RegistersFit peak) (input : first.input = registerWord raw)
    (output : first.output = parkedBlank) (blank : first.work s.rawTape = parkedBlank)
    (quota : first.work s.quotaTape = registerWord (List.replicate cap true)) :
    let copied := first.cappedCopyExit s.rawTape s.quotaTape raw cap
    let last := { copied.setWork s.rawTape (registerWord (raw.take cap)) with
      input := registerWord raw }
    WorkspaceBetween s.readCapped first last raw.length (2 * peak + 2) ∧ last.Parked ∧
      last.Markers ∧ last.RegistersFit peak ∧
      last.work s.rawTape = registerWord (raw.take cap) ∧
      ∀ i, i ≠ s.rawTape → i ≠ s.quotaTape → last.work i = first.work i := by
  intro copied last
  have pos : 1 ≤ peak := by omega
  have distinct : s.rawTape ≠ s.quotaTape := by
    intro eq
    have h := congrArg Fin.val eq
    change op.tapeCount + 1 = op.tapeCount + 2 at h
    omega
  have scan := copyCappedInput_between s.rawTape s.quotaTape distinct first raw cap peak
    input blank quota parked (MachineTapes.within _ fits (by rw [input]; change 1 ≤ _; omega)
      (by rw [output]; rfl))
  obtain ⟨park, marks, cells, copiedCells, other⟩ :=
    first.cappedCopyExit_spec s.rawTape s.quotaTape raw cap parked markers
  have copiedFit : copied.RegistersFit peak := by
    intro i
    by_cases dst : i = s.rawTape
    · subst i
      refine ⟨?_, fun j hj => ?_⟩
      · change (if s.rawTape = s.rawTape then _ else _ : Tape).head ≤ _
        rw [ite_eq_left rfl]
        change min raw.length cap + 1 ≤ peak
        exact (Nat.add_le_add_right (min_le_right _ _) 1).trans capFit
      · rw [copiedCells]
        exact registerWord_blank_after j (by rw [List.length_take]; omega)
    · by_cases iq : i = s.quotaTape
      · subst i
        change (if s.quotaTape = s.rawTape then _ else if s.quotaTape = s.quotaTape then _ else _ :
          Tape).head ≤ _ ∧ _
        rw [ite_eq_right distinct.symm, ite_eq_left rfl]
        refine ⟨(Nat.add_le_add_right (min_le_right _ _) 1).trans capFit, fun j hj => ?_⟩
        change (if s.quotaTape = s.rawTape then _ else if s.quotaTape = s.quotaTape then _ else _ :
          Tape).cells j = Γ.blank
        rw [ite_eq_right distinct.symm, ite_eq_left rfl]
        exact registerWord_blank_after (word := List.replicate cap true) j (by
          rw [List.length_replicate]
          omega)
      · rw [other i dst iq]
        exact fits i
  have inputBound : copied.input.head ≤ raw.length + 1 :=
    Nat.add_le_add_right (min_le_left _ _) 1
  obtain ⟨rewind, bp, bm, bf⟩ := rewindCopiedInput_run s.rawTape copied raw (raw.take cap) peak
    pos park marks copiedFit inputBound output cells copiedCells
  refine ⟨(scan.mono (by omega)).seq_parked (by omega) (markers.cfg _) park rewind,
    bp, bm, bf, MachineTapes.setWork_at _ _ _, ?_⟩
  intro i hi hq
  exact (MachineTapes.setWork_elsewhere copied hi _).trans (other i hi hq)

end RelativizedClasses.CircuitIteration.OracleBootLayout
