import SchubertSandwich.Permanents.CircuitCookLevinBlockIndex
import SchubertSandwich.Permanents.CircuitCookLevinSignals

/-! # One sequential layer for a tape step

Each next signal has a block of the same length. The last positive wire
in that block carries the next value.
-/

namespace Permanents

open Complexity Complexity.SAT

/-- A term atom refers to a shared constant or to a signal of the previous layer. -/
def CircuitAtom.wire {Q : Type} (one zero : Lit) (previous : CircuitSignal Q → Lit) :
    CircuitAtom Q → Lit
  | .inl value => if value then one else zero
  | .inr signal => previous signal

/-- Eight conjunction gates and one disjunction gate per read, then an output copy. -/
def circuitStepStride (machine : NTM 1) (positions : ℕ) : ℕ :=
  let reads := circuitReadCount machine positions
  reads * 8 + reads + 1

/-- The formula for a signal of the next layer, translated to input-wire indices. -/
noncomputable def circuitStepTerms (machine : NTM 1) (positions : ℕ) (choice : Bool)
    (one zero : Lit) (previous : CircuitSignal machine.Q → Lit)
    (index : Fin (circuitSignalCount machine positions)) : List (List Lit) :=
  (circuitTransitionTerms machine positions choice
    (circuitSignalOfIndex machine positions index)).map
      (List.map (CircuitAtom.wire one zero previous))

private theorem circuitStepTerms_size (machine : NTM 1) (positions : ℕ) (choice : Bool)
    (one zero : Lit) (previous : CircuitSignal machine.Q → Lit)
    (index : Fin (circuitSignalCount machine positions)) :
    let terms := circuitStepTerms machine positions choice one zero previous index
    (terms.map List.length).sum + terms.length + 1 = circuitStepStride machine positions := by
  let terms := circuitStepTerms machine positions choice one zero previous index
  change (terms.map List.length).sum + terms.length + 1 = _
  have hlength : terms.length = circuitReadCount machine positions := by
    dsimp only [terms, circuitStepTerms]
    rw [List.length_map, circuitTransitionTerms_length]
  have hvalues : terms.map List.length = List.replicate terms.length 8 := by
    rw [← List.map_const']
    apply List.map_congr_left
    intro term ht
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp ht
    exact (List.length_map _).trans (circuitTransitionTerms_term_length _ _ _ _ hr)
  rw [hvalues, List.sum_replicate_nat, hlength, circuitStepStride]

private theorem circuitStepTerms_range (machine : NTM 1) (positions : ℕ) (choice : Bool)
    {one zero : Lit} {previous : CircuitSignal machine.Q → Lit} {width : ℕ}
    (hone : one.var < width) (hzero : zero.var < width)
    (hprevious : ∀ signal, signal.inWindow positions → (previous signal).var < width)
    (index : Fin (circuitSignalCount machine positions)) :
    ∀ term ∈ circuitStepTerms machine positions choice one zero previous index, ∀ wire ∈ term,
      wire.var < width := by
  intro term ht wire hw
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp ht
  obtain ⟨atom, ha, rfl⟩ := List.mem_map.mp hw
  have h := circuitTransitionTerms_inWindow machine positions choice
    (circuitSignalOfIndex_inWindow machine positions index) row hr atom ha
  cases atom with
  | inl bit => cases bit <;> assumption
  | inr signal => exact hprevious signal h

/-- Compile the gates for one configuration step. -/
noncomputable def circuitStep (machine : NTM 1) (positions width : ℕ) (choice : Bool)
    (one zero : Lit) (previous : CircuitSignal machine.Q → Lit) : List CircuitGate :=
  circuitLayer width (circuitStepStride machine positions) one zero
    (circuitStepTerms machine positions choice one zero previous)

/-- The step has one fixed-size block for each target signal. -/
theorem circuitStep_length (machine : NTM 1) (positions width : ℕ) (choice : Bool)
    (one zero : Lit) (previous : CircuitSignal machine.Q → Lit) :
    (circuitStep machine positions width choice one zero previous).length =
      circuitSignalCount machine positions * circuitStepStride machine positions :=
  circuitLayer_length width _ one zero _
    (circuitStepTerms_size machine positions choice one zero previous)

/-- The step reads only wires already assigned before the step. -/
theorem circuitStep_ordered (machine : NTM 1) (positions : ℕ) (choice : Bool)
    {one zero : Lit} {previous : CircuitSignal machine.Q → Lit} {width : ℕ}
    (hone : one.var < width) (hzero : zero.var < width)
    (hprevious : ∀ signal, signal.inWindow positions → (previous signal).var < width) :
    circuitGatesInOrder width (circuitStep machine positions width choice one zero previous) := by
  apply circuitLayer_ordered _ (circuitStepTerms_size machine positions choice one zero previous)
    hone hzero
  intro index term ht wire hw
  exact circuitStepTerms_range machine positions choice hone hzero hprevious index term ht wire hw

private theorem circuitStepTerms_eval (machine : NTM 1) (positions : ℕ) (choice : Bool)
    (a : Assignment) (cfg : Cfg 1 machine.Q)
    {one zero : Lit} {previous : CircuitSignal machine.Q → Lit}
    (htrue : one.eval a = true) (hfalse : zero.eval a = false)
    (hprev : ∀ signal, signal.inWindow positions → (previous signal).eval a = signal.eval cfg)
    (index : Fin (circuitSignalCount machine positions))
    (within : ∀ tape, (circuitTape cfg tape).head < positions) :
    (circuitStepTerms machine positions choice one zero previous index).any
        (fun term => term.all (Lit.eval a)) =
      (circuitSignalOfIndex machine positions index).eval (traceStep machine cfg choice) := by
  let signal := circuitSignalOfIndex machine positions index
  let rows := circuitTransitionTerms machine positions choice signal
  trans rows.any (fun row => row.all (CircuitAtom.eval cfg))
  · have hrow (row : List (CircuitAtom machine.Q)) (hr : row ∈ rows) :
        (row.map (CircuitAtom.wire one zero previous)).all (Lit.eval a) =
          row.all (CircuitAtom.eval cfg) := by
      have hatom (atom : CircuitAtom machine.Q) (ha : atom ∈ row) :
          (CircuitAtom.wire one zero previous atom).eval a = atom.eval cfg := by
        have h := circuitTransitionTerms_inWindow machine positions choice
          (circuitSignalOfIndex_inWindow machine positions index) row hr atom ha
        cases atom with
        | inl bit => cases bit <;> assumption
        | inr s => exact hprev s h
      rw [List.all_map]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, Function.comp_apply]
      constructor
      · intro h atom ha
        exact (hatom atom ha).symm.trans (h atom ha)
      · intro h atom ha
        exact (hatom atom ha).trans (h atom ha)
    rw [circuitStepTerms, List.any_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Function.comp_apply]
    constructor <;> rintro ⟨row, hr, h⟩
    all_goals exact ⟨row, hr, by simpa only [hrow row hr] using h⟩
  · exact circuitTransitionTerms_eval machine cfg within choice signal

/-- Block endpoints carry the one-hot signals of the next configuration. -/
theorem circuitStep_eval (machine : NTM 1) (positions : ℕ) (choice : Bool)
    (a : Assignment) (cfg : Cfg 1 machine.Q)
    {one zero : Lit} {previous : CircuitSignal machine.Q → Lit}
    (hone : one.var < a.length) (hzero : zero.var < a.length)
    (htrue : one.eval a = true) (hfalse : zero.eval a = false)
    (hprevious : ∀ signal, signal.inWindow positions → (previous signal).var < a.length)
    (hprev : ∀ signal, signal.inWindow positions → (previous signal).eval a = signal.eval cfg)
    (within : ∀ tape, (circuitTape cfg tape).head < positions)
    (index : Fin (circuitSignalCount machine positions)) :
    (circuitTrace a (circuitStep machine positions a.length choice one zero previous)).get
        (a.length + (index.val + 1) * circuitStepStride machine positions - 1) =
      (circuitSignalOfIndex machine positions index).eval (traceStep machine cfg choice) := by
  rw [circuitStep, circuitLayer_eval a _ (circuitStepTerms_size _ _ _ _ _ _)
    hone hzero htrue hfalse (fun i term ht wire hw =>
      circuitStepTerms_range machine positions choice hone hzero hprevious i term ht wire hw)]
  exact circuitStepTerms_eval machine positions choice a cfg htrue hfalse hprev index within

/-- Every signal formula has one row per read tuple. -/
theorem circuitStepTerms_length (machine : NTM 1) (positions : ℕ) (choice : Bool)
    (one zero : Lit) (previous : CircuitSignal machine.Q → Lit)
    (index : Fin (circuitSignalCount machine positions)) :
    (circuitStepTerms machine positions choice one zero previous index).length =
      circuitReadCount machine positions := by
  rw [circuitStepTerms, List.length_map, circuitTransitionTerms_length]

/-- Every row of a signal formula has eight literal positions. -/
theorem circuitStepTerms_row_length (machine : NTM 1) (positions : ℕ) (choice : Bool)
    (one zero : Lit) (previous : CircuitSignal machine.Q → Lit)
    (index : Fin (circuitSignalCount machine positions)) {term : List Lit}
    (h : term ∈ circuitStepTerms machine positions choice one zero previous index) :
    term.length = 8 := by
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp h
  exact (List.length_map _).trans (circuitTransitionTerms_term_length _ _ _ _ hr)

/-- A step gate is in the block for its target signal. -/
theorem circuitStep_get (machine : NTM 1) (positions width : ℕ) (choice : Bool)
    (one zero : Lit) (previous : CircuitSignal machine.Q → Lit)
    (index : Fin (circuitSignalCount machine positions))
    (offset : ℕ) (hoffset : offset < circuitStepStride machine positions) :
    let gates := circuitStep machine positions width choice one zero previous
    gates[index.val * circuitStepStride machine positions + offset]? =
      (circuitFormula (width + index.val * circuitStepStride machine positions) one zero
        (circuitStepTerms machine positions choice one zero previous index))[offset]? :=
  circuitLayer_gate width _ one zero _
    (circuitStepTerms_size machine positions choice one zero previous) index offset hoffset

/-- Read a single literal from the indexed local read tuple. -/
theorem circuitStepTerms_get (machine : NTM 1) (positions : ℕ) (choice : Bool)
    (one zero : Lit) (previous : CircuitSignal machine.Q → Lit)
    (index : Fin (circuitSignalCount machine positions))
    (row : Fin (circuitReadCount machine positions)) (col : Fin 8) :
    let terms := circuitStepTerms machine positions choice one zero previous index
    (terms[row.val]'(by rw [circuitStepTerms_length]; exact row.isLt))[col.val]? =
      some (CircuitAtom.wire one zero previous
        ((circuitReadOfIndex machine positions row).atom machine choice
          (circuitSignalOfIndex machine positions index) col)) := by
  dsimp only
  simp only [circuitStepTerms, List.getElem_map, List.getElem?_map]
  have hr : row.val <
      (circuitTransitionTerms machine positions choice
        (circuitSignalOfIndex machine positions index)).length := by
    rw [circuitTransitionTerms_length]
    exact row.isLt
  rw [circuitTransitionTerms_get machine positions choice _ ⟨row.val, hr⟩ col]
  rfl

end Permanents
