import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.CircuitDirectory

/-! # Keep each accepted free-chart row before the stable output compaction -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- A row is accepted precisely when it is present, usable and true. -/
abbrev qeFinalAcceptedFrame (S : LayerSchedule) (q rows chartBase stride denominator : ℕ) :
    LayerSchedule :=
  let A := chartTruthFoldPrepare q
  let load := chartTruthFoldInputRoute q rows chartBase stride denominator 0 false
  S.routeInto (A.carryAlong S.width) (A.carryRoute load AddressedGate.copy)

/-- Address the final acceptance gates and retained register copies. -/
theorem qeFinalAcceptedFrame_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q rows chartBase stride denominator : List Bool → ℕ}
    (hq : UnaryFn q) (hr : DirectoryNat rows) (hb : DirectoryNat chartBase) (hs : DirectoryNat
      stride)
    (hd : DirectoryNat denominator) :
    LayerDirectory (fun x => qeFinalAcceptedFrame (S x) (q x) (rows x) (chartBase x) (stride x)
      (denominator x)) :=
  hS.routeCarryAlong (chartTruthFoldPrepareDirectory hq) hS.width
    (chartTruthFoldInputRouter hq hr hb hs hd (.constant 0) (FPPred.const (false = true)))
    (fun _ _ hi => .copy hi)

/-- Read the exact acceptance flags, with false on padded rows, and all original registers. -/
theorem qeFinalAcceptedFrame_reads (S : LayerSchedule) {q rows chartBase stride denominator : ℕ}
    (input : Fin S.literalCount → Bool) :
    let T := qeFinalAcceptedFrame S q rows chartBase stride denominator
    let read := S.contents input S.depth
    (∀ i : Fin (2 ^ q), T.contents input T.depth i.val = if i.val < rows then
      chartTruthFoldSlotFlag read chartBase stride denominator 0 false i.val else false) ∧
    ∀ i : ℕ, T.contents input T.depth (3 * 2 ^ q + i) = read i := by
  intro T read
  let A := chartTruthFoldPrepare q
  let load := chartTruthFoldInputRoute q rows chartBase stride denominator 0 false
  let args (i : Fin A.literalCount) := (load i.val).eval read
  let kept (i : Fin S.width) := read i.val
  have h := S.routeCarryAlong_contents A S.width load AddressedGate.copy input
  change T.contents input T.depth = (A.carryAlong S.width).contents (A.carryInputs args kept)
    A.depth at h
  rw [h]
  constructor
  · intro i
    rw [A.carryAlong_core args kept (i.isLt.trans_le A.resultCount_le)]
    exact (chartTruthFoldPrepare_at args i).trans
      (chartTruthFoldFlag_route (slots := rows) (rows := chartBase) (stride := stride)
        (denominator := denominator) (truths := 0) read false i)
  · intro i
    by_cases hi : i < S.width
    · exact A.carryAlong_retained args kept le_rfl ⟨i, hi⟩
    · exact (contents_zero_outside (A.carryAlong S.width) _ _ _
        (by change ¬ 3 * 2 ^ q + i < 3 * 2 ^ q + S.width; omega)).trans
        (contents_zero_outside S input S.depth i hi).symm

/-- The final acceptance frame adds three layers to the source clock. -/
theorem qeFinalAcceptedFrame_depth (S : LayerSchedule) (q rows chartBase stride denominator : ℕ) :
    (qeFinalAcceptedFrame S q rows chartBase stride denominator).depth = S.depth + 3 := by
  rfl

end RelativizedClasses
