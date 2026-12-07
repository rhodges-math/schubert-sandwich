import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Arithmetic.ComparePlacement
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.WriteArithmeticField
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.ConsecutiveTapeBlocks

/-! # Extracting two finite branch flags from parked scan histories -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Two preserved histories and two output flags precede the independent callback work. -/
abbrev lastFlagPairCount (flag : RegisterTransform (fun word => [word.getLastD false])) : ℕ :=
  4 + 2 * (flag.workCount + 2)

/-- The common fixed positions of the two history words and their results. -/
abbrev lastFlagPairLive (flag : RegisterTransform (fun word => [word.getLastD false])) :
    Fin 4 ↪ Fin (lastFlagPairCount flag) :=
  tapeSlice 0 _ _ (by change 0 + 4 ≤ 4 + 2 * (flag.workCount + 2); omega)

private abbrev flagPairFirst (flag : RegisterTransform (fun word => [word.getLastD false])) :
    Fin (flag.workCount + 2) ↪ Fin (lastFlagPairCount flag) :=
  tapeSlice 4 _ _ (by change 4 + (flag.workCount + 2) ≤ 4 + 2 * (flag.workCount + 2); omega)

private abbrev flagPairSecond (flag : RegisterTransform (fun word => [word.getLastD false])) :
    Fin (flag.workCount + 2) ↪ Fin (lastFlagPairCount flag) :=
  tapeSlice (4 + (flag.workCount + 2)) _ _ (by
    change 4 + (flag.workCount + 2) + (flag.workCount + 2) ≤ 4 + 2 * (flag.workCount + 2)
    omega)

/-- Extract the last bit of each parked history using a single finite-state primitive. -/
noncomputable def lastFlagPairTM (flag : RegisterTransform (fun word => [word.getLastD false])) :
    TM (lastFlagPairCount flag) :=
  let live := lastFlagPairLive flag
  seqTM (writeShortFieldTM flag (live 0) (live 2) (flagPairFirst flag))
    (writeShortFieldTM flag (live 1) (live 3) (flagPairSecond flag))

/-- The two flag outputs retain their exact original history tests. -/
theorem lastFlagPair_between (flag : RegisterTransform (fun word => [word.getLastD false]))
    {inputLength cap : ℕ} (first : MachineTapes (lastFlagPairCount flag))
    (ready : RegisterFrameReady first inputLength cap) (left right : List Bool)
    (leftHere : first.work (lastFlagPairLive flag 0) = registerWord left)
    (rightHere : first.work (lastFlagPairLive flag 1) = registerWord right)
    (free : ∀ i, 2 ≤ i.val → first.work i = parkedBlank)
    (leftFit : left.length + 1 ≤ cap) (rightFit : right.length + 1 ≤ cap)
    (leftTime : 1 + flag.timeBound.eval left.length ≤ cap)
    (rightTime : 1 + flag.timeBound.eval right.length ≤ cap) :
    ∃ finish, WorkspaceBetween (lastFlagPairTM flag) first finish inputLength (4 * cap + 5) ∧
      RegisterFrameReady finish inputLength cap ∧ finish.input = first.input ∧
      finish.work (lastFlagPairLive flag 2) = registerWord [left.getLastD false] ∧
      finish.work (lastFlagPairLive flag 3) = registerWord [right.getLastD false] := by
  let live := lastFlagPairLive flag
  let a := flagPairFirst flag
  let b := flagPairSecond flag
  have noA (j : Fin 4) : live j ∉ Set.range a := by
    intro inside
    have h := ((mem_tapeSlice _ _).mp inside).1
    change 4 ≤ 0 + j.val at h
    have lt := j.isLt
    omega
  have noB (j : Fin 4) : live j ∉ Set.range b := by
    intro inside
    have h := ((mem_tapeSlice _ _).mp inside).1
    change 4 + (flag.workCount + 2) ≤ 0 + j.val at h
    have lt := j.isLt
    omega
  obtain ⟨middle, step, middleReady, keepsInput, leftWord, stable⟩ :=
    writeShortField_between flag (live 0) (live 2) a (noA 0) (noA 2) first ready left leftHere
      (fun j => free _ (by change 2 ≤ 4 + j.val; omega)) (free _ (by
        change 2 ≤ 0 + 2; decide)) leftFit leftTime
  have different (j : Fin 4) (other : j ≠ 2) : live j ≠ live 2 :=
    fun same => other (live.injective same)
  have bBlank (j : Fin (flag.workCount + 2)) : middle.work (b j) = parkedBlank := by
    have outside : b j ∉ Set.range a := by
      intro inside
      have fit := ((mem_tapeSlice _ _).mp inside).2
      change 4 + (flag.workCount + 2) + j.val < 4 + (flag.workCount + 2) at fit
      omega
    have outsideDest : b j ≠ live 2 := fun same => noB 2 ⟨j, same⟩
    exact (stable _ outside outsideDest).trans (free _ (by
      change 2 ≤ 4 + (flag.workCount + 2) + j.val; omega))
  obtain ⟨finish, later, finishReady, input, rightWord, retained⟩ :=
    writeShortField_between flag (live 1) (live 3) b (noB 1) (noB 3) middle middleReady right
      ((stable _ (noA 1) (different 1 (by decide))).trans rightHere) bBlank
      ((stable _ (noA 3) (different 3 (by decide))).trans (free _ (by
        change 2 ≤ 0 + 3; decide))) rightFit rightTime
  have firstStill := (retained _ (noB 2) (fun h => (by decide : (2 : Fin 4) ≠ 3) (live.injective
    h))).trans
    leftWord
  have sequence := WorkspaceBetween.seq_parked (by omega) (ready.markers.cfg _) middleReady.parked
    step later
  exact ⟨finish, sequence, finishReady, input.trans keepsInput, firstStill, rightWord⟩

end RelativizedClasses
