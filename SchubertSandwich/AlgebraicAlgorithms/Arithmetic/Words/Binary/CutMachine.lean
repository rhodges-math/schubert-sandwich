import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.PaddingScan
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.CursorFrames
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.RegisterPhasePlacement
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.ParkedRegisterAppend

/-! # Cutting a packed address at a unary width boundary -/

namespace RelativizedClasses

open Complexity Complexity.TM

private abbrev cutScanSlots : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)

private def padCutDigit (_ : Unit) (bit _ : Bool) : Unit × Bool := ((), bit)

/-- Read a fixed-width low part and copy the unconsumed high part into a separate register. -/
noncomputable def binaryCutTM : TM 4 :=
  seqTM (embedWorkTM (binaryRegisterScanTM padCutDigit ()) cutScanSlots)
    (seqTM (appendAndParkTM 0 3) (rewindRegistersTM 1 [2]))

/-- The four-register frame keeps the source and its width clock alongside the two results. -/
def binaryCutFrame (input : Tape) (word clock lowWord suffix : List Bool) : MachineTapes 4 :=
  ⟨input, fun i => if i = 0 then registerWord word else if i = 1 then registerWord clock
    else if i = 2 then registerWord lowWord else registerWord suffix, parkedBlank⟩

private theorem binaryCutCursor_ready (input : Tape) (word clock lowWord : List Bool)
    (inputLength capacity : ℕ) (inputParked : Parked input) (inputMarker : input.StartInvariant)
    (inputHead : input.head ≤ inputLength + 1)
    (wordFit : word.length + 2 ≤ capacity) (clockFit : clock.length + 2 ≤ capacity)
    (prefixFit : lowWord.length + 2 ≤ capacity) {index : ℕ} (indexFit : index + 1 ≤ capacity) :
    let localTapes := binaryRegisterScanFrame input parkedBlank word clock lowWord index index
    let frame := binaryCutFrame input word clock [] []
    RegisterFrameReady (localTapes.embed cutScanSlots frame.work) inputLength capacity := by
  dsimp only
  let frame := binaryCutFrame input word clock [] []
  let localTapes := binaryRegisterScanFrame input parkedBlank word clock lowWord index index
  have localReady : RegisterFrameReady localTapes inputLength capacity := by
    refine ⟨⟨inputParked, fun i => ?_, parked_parkedBlank⟩,
      ⟨inputMarker, fun i => ?_, startInvariant_initNil.move .right⟩, fun i => ?_, inputHead, rfl⟩
    · fin_cases i <;> apply binaryWordCursor_parked
    · fin_cases i <;> apply binaryWordCursor_invariant
    · have tapeFit (w : List Bool) (i : ℕ) (len : w.length ≤ capacity) (move : i + 1 ≤ capacity) :
          (binaryWordCursor w i).head ≤ capacity ∧
            ∀ j, capacity < j → (binaryWordCursor w i).cells j = Γ.blank :=
        ⟨move, fun j h => registerWord_blank_after j (by omega)⟩
      fin_cases i
      · exact tapeFit word index (by omega) indexFit
      · exact tapeFit clock index (by omega) indexFit
      · exact tapeFit lowWord lowWord.length (by omega) (by omega)
  have globalReady : RegisterFrameReady frame inputLength capacity := by
    refine ⟨⟨inputParked, fun i => ?_, parked_parkedBlank⟩,
      ⟨inputMarker, fun i => ?_, startInvariant_initNil.move .right⟩, fun i => ?_, inputHead, rfl⟩
    · fin_cases i <;> apply registerWord_parked
    · fin_cases i <;> apply registerWord_invariant
    · have tapeFit (w : List Bool) (len : w.length ≤ capacity) :
          (registerWord w).head ≤ capacity ∧ ∀ j, capacity < j → (registerWord w).cells j
            = Γ.blank :=
        ⟨by change 1 ≤ capacity; omega, fun j h => registerWord_blank_after j (by omega)⟩
      fin_cases i
      · exact tapeFit word (by omega)
      · exact tapeFit clock (by omega)
      · exact tapeFit [] (by simp)
      · exact tapeFit [] (by simp)
  exact localReady.embed globalReady cutScanSlots

/-- The low part is zero-extended to the width while the high part is copied verbatim. -/
theorem binaryCut_between (input : Tape) (word clock : List Bool)
    (inputLength capacity : ℕ) (inputParked : Parked input) (inputMarker : input.StartInvariant)
    (inputHead : input.head ≤ inputLength + 1)
    (wordFit : word.length + 2 ≤ capacity) (clockFit : clock.length + 2 ≤ capacity) :
    let start := binaryCutFrame input word clock [] []
    let finish := binaryCutFrame input word clock (addressAtWidth clock.length word)
      (word.drop clock.length)
    WorkspaceBetween binaryCutTM start finish inputLength (4 * capacity + 2) ∧
      RegisterFrameReady finish inputLength (2 * capacity) := by
  let lowWord := addressAtWidth clock.length word
  let suffix := word.drop clock.length
  let start := binaryCutFrame input word clock [] []
  let localFirst := binaryRegisterScanFrame input parkedBlank word clock [] 0 0
  let localLast := binaryRegisterScanFrame input parkedBlank word clock lowWord clock.length
    clock.length
  let middle := localLast.embed cutScanSlots start.work
  let copied := (middle.rewindAt 0).setWork 3 (registerWord suffix)
  let finish := binaryCutFrame input word clock lowWord suffix
  have prefixLen : lowWord.length = clock.length := by
    rw [show lowWord = addressAtWidth clock.length word from rfl, addressAtWidth_eq]
    exact Nat.length_toBitsLE _ _
  have suffixLen : suffix.length ≤ word.length := by
    simp only [suffix, List.length_drop]
    omega
  have sameStart : localFirst.embed cutScanSlots start.work = start := by
    refine MachineTapes.embed_eq _ _ _ rfl rfl ?_
    intro i
    fin_cases i <;> rfl
  have localScan := binaryPad_between input parkedBlank inputParked parked_parkedBlank
    inputLength inputHead rfl word clock
  have fitFirst : RegisterFrameReady start inputLength capacity := sameStart ▸
    binaryCutCursor_ready input word clock [] inputLength capacity inputParked inputMarker
      inputHead wordFit clockFit (by simp; omega) (by omega : 0 + 1 ≤ capacity)
  have fitMiddle : RegisterFrameReady middle inputLength capacity :=
    binaryCutCursor_ready input word clock lowWord inputLength capacity inputParked inputMarker
      inputHead wordFit clockFit (by omega) (by omega : clock.length + 1 ≤ capacity)
  have scan := (localScan.mono (by omega : clock.length + 2 ≤ capacity)).placed fitFirst
    le_rfl cutScanSlots rfl rfl (by intro i; fin_cases i <;> rfl)
  have source : middle.work 0 = binaryWordCursor word clock.length :=
    MachineTapes.embed_at localLast cutScanSlots start.work (0 : Fin 3)
  have dest : middle.work 3 = parkedBlank := by
    apply MachineTapes.embed_outside
    rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    have less := i.isLt
    change i.val = 3 at he
    omega
  have copy := appendAndPark_between (by decide : (0 : Fin 4) ≠ 3) middle fitMiddle
    (before := []) (suffix := suffix)
    (by rw [source]; exact binaryWordCursor_suffix word clock.length)
    (by rw [dest]; exact binaryWordCursor_prefix [])
  have copiedReady : RegisterFrameReady copied inputLength (2 * capacity) :=
    copy.2.mono (by omega)
  obtain ⟨rewinds, ready⟩ := rewindRegisters_between 1 [2] copied copiedReady (by omega)
  have sameFinish : rewindRegistersFrame [1, 2] copied = finish := by
    refine MachineTapes.ext_work ?_ ?_ ?_
    · rfl
    · have clockTape : middle.work 1 = binaryWordCursor clock clock.length :=
        MachineTapes.embed_at localLast cutScanSlots start.work (1 : Fin 3)
      have lowTape : middle.work 2 = binaryWordCursor lowWord lowWord.length :=
        MachineTapes.embed_at localLast cutScanSlots start.work (2 : Fin 3)
      intro i
      fin_cases i <;>
        simp [rewindRegistersFrame, copied, finish, MachineTapes.rewindAt, MachineTapes.setWork,
          Function.update, binaryCutFrame]
      · rw [source]
        rfl
      · rw [clockTape]
        rfl
      · rw [lowTape]
        rfl
    · rfl
  rw [sameFinish] at rewinds ready
  have copyRun : WorkspaceBetween (appendAndParkTM 0 3) middle copied inputLength
      (4 * capacity + 2) := copy.1.mono (by omega)
  exact ⟨(scan.mono (by omega : capacity ≤ 4 * capacity + 2)).seq_parked
    (by omega) (fitFirst.markers.cfg _) fitMiddle.parked
    (copyRun.seq_parked (by omega) (fitMiddle.markers.cfg _) copiedReady.parked (rewinds.mono
      (by omega))),
    ready⟩

end RelativizedClasses
