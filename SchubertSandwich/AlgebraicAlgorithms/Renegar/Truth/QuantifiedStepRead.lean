import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.QuantifiedStep
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.RecoveredChart.BankRead
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.QuantifiedProfileFlags

/-! # A quantified step returns truth at every realized augmented sign profile -/

namespace RelativizedClasses

open PolynomialSystems

private theorem quantifiedInput_profile {next kept : ℕ}
    (signs : Fin next → SignType) (metadata : Fin kept → Bool) (i : Fin (1 + 2 * next)) :
    let A := qeQuantifiedTruthSource next kept
    A.contents (fun k => qeTruthInputBit signs metadata k.val) A.depth (0 + i.val) =
      qeRetainedRowBits signs i := by
  intro A
  rw [Nat.zero_add]
  let j : Fin (1 + 2 * next + kept) := i.castLE (Nat.le_add_right _ _)
  have h := bitSource_contents (fun k : Fin (1 + 2 * next + kept) =>
    qeTruthInputBit signs metadata k.val) j
  exact h.trans (qeTruthInputBit_sign signs metadata i)

private theorem quantifiedInput_metadata {next kept : ℕ}
    (signs : Fin next → SignType) (metadata : Fin kept → Bool) (i : Fin kept) :
    let A := qeQuantifiedTruthSource next kept
    A.contents (fun k => qeTruthInputBit signs metadata k.val) A.depth (1 + 2 * next + i.val) =
      metadata i := by
  let j : Fin (1 + 2 * next + kept) := ⟨1 + 2 * next + i.val, Nat.add_lt_add_left i.isLt _⟩
  have h := bitSource_contents (fun k : Fin (1 + 2 * next + kept) =>
    qeTruthInputBit signs metadata k.val) j
  exact h.trans (qeTruthInputBit_metadata signs metadata i)

/-- The quantified truth circuit computes the projected state's truth on its sign profiles. -/
theorem qeQuantifiedTruthStep_exact {blocks : List RealBlock} {block : RealBlock}
    {q d kept chartWorkspace chartClock truthWorkspace truthClock : ℕ}
    (S : BlockState (blocks ++ [block])) (hd : 1 < d) (he : Even d)
    (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (previous : LayerSchedule) (metadata : Fin kept → Bool)
    (hLiteral : previous.literalCount = 1 + 2 * S.tests + kept) (hResult : previous.resultCount = 1)
    (hTruth : S.SignTruth (fun signs =>
      previous.contents (fun i => qeTruthInputBit signs metadata i.val) previous.depth 0)) :
    let Q := S.eliminateLastAugmented d hd he hDegree
    let n := block.2
    let slots := recoveryChartSlots n d
    let children := samplingTruthFoldRowCount S.tests n d slots
    let A := qeQuantifiedTruthSource Q.tests kept
    let F := qeQuantifiedTruthFrame S.tests Q.tests n d kept chartWorkspace chartClock
    let T := qeQuantifiedTruthStep previous q S.tests Q.tests n d kept chartWorkspace chartClock
      truthWorkspace truthClock (samplingTruthFoldUniversal block.1)
    children ≤ 2 ^ q →
    (∀ i < max 1 (samplingShapeOrdinal S.tests n d).size,
      let W := qeRecoveredChartWorker (bitSource A.width) S.tests n d 0 i
      W.width ≤ chartWorkspace ∧ W.depth ≤ chartClock) →
    (∀ i < max 1 children,
      let W := qeQuantifiedChild previous F S.tests Q.tests n d kept i
      W.width ≤ truthWorkspace ∧ W.depth ≤ truthClock) →
    Q.SignTruth (fun signs => T.contents (fun i => qeTruthInputBit signs metadata i.val)
      T.depth 0) := by
  intro Q n slots children A F T hChildren hCharts hWorkers x
  let signs := Q.signVector x
  let input (i : Fin A.literalCount) := qeTruthInputBit signs metadata i.val
  let truth (signs : Fin S.tests → SignType) :=
    previous.contents (fun i => qeTruthInputBit signs metadata i.val) previous.depth 0
  have hInput (i : Fin (1 + 2 * Q.tests)) :
      A.contents input A.depth (0 + i.val) = qeRetainedRowBits signs i :=
    quantifiedInput_profile (next := Q.tests) (kept := kept) signs metadata i
  obtain ⟨hRows, hKeep⟩ :=
    qeRecoveredChartBank_reads (source := A) (d := d) (rowStart := 0)
      (workspace := chartWorkspace) (clock := chartClock) S x hd he hDegree input hInput hCharts
  let previousArm := qeQuantifiedChild previous F S.tests Q.tests n d kept
  let U := qeBlockTruthSchedule F q S.tests n d slots 0 truthWorkspace truthClock
    (samplingTruthFoldUniversal block.1) previousArm
  let read := F.contents input F.depth
  let B := bitSource F.width
  let args (i : Fin B.literalCount) := read i.val
  let address := qeRecoveredChartBankWidth S.tests n d + (1 + 2 * Q.tests)
  have hArgs : B.contents args 0 = read := by
    funext i
    by_cases h : i < F.width
    · exact bitSource_contents args ⟨i, h⟩
    · exact (contents_zero_outside B args 0 i h).trans (contents_zero_outside F input
        F.depth i h).symm
  have hMeta (i : Fin kept) : B.contents args B.depth (address + i.val) = metadata i := by
    let j : Fin A.width := ⟨1 + 2 * Q.tests + i.val, Nat.add_lt_add_left i.isLt _⟩
    calc
      _ = read (address + i.val) := congrFun hArgs _
      _ = A.contents input A.depth j.val := by
        simpa only [address, j, Nat.add_assoc] using hKeep j
      _ = metadata i :=
        quantifiedInput_metadata (next := Q.tests) (kept := kept) signs metadata i
  have hChild (s : SamplingShape S.tests n d) (r : Fin slots)
      (hUse : samplingRecoveredRowUsable S.tests n d (samplingTruthFoldChartRead slots 0 read s)
        r.val = true) :
      let w := previousArm (samplingTruthFoldRowIndex s r).val
      w.contents args w.depth 0 =
        truth (samplingRecoveredInputProfile S.tests n d (samplingTruthFoldChartRead slots 0
          read s) r.val) := by
    let row := (samplingTruthFoldRowIndex s r).val
    exact qeChildTruthWorker_bit B previous S.tests n d 0 address row kept args _ metadata hLiteral
      (fun i => hArgs.symm ▸ (hRows s).inputFlags r hUse i) hMeta
  have hCore := qeBlockTruthSchedule_exact (source := F) (rows := 0) (q := q)

    (d := d) (capacity := slots)
    (workspace := truthWorkspace) (clock := truthClock) S x hd he hDegree hChildren truth hTruth
    previousArm input (fun _ => rfl) hRows (fun _ => hResult)
    (fun i hi => (hWorkers i hi).1) (fun i hi => (hWorkers i hi).2) hChild
  change T.contents input T.depth 0 = true ↔ Q.truth x
  have hBit := congrFun (LayerSchedule.routeInto_contents U (bitSource 1) AddressedGate.copy
    input) 0
  change T.contents input T.depth 0 = _ at hBit
  exact (congrArg (· = true) (hBit.trans (bitSource_contents _ (0 : Fin 1)))).to_iff.trans hCore

end RelativizedClasses
