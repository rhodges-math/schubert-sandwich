import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Schedule.Core

/-! # Preserve the previous atom bank alongside the stationarity polynomial -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial Matrix WithinExponent

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Pack the output polynomial and the saved operands without a register gap. -/
def stationarityRetainingPack (q width wire : ℕ) : AddressedGate :=
  let P := stationarityGradientPrefix q
  if wire < P then .copy wire else .copy (width + (wire - P))

/-- Run one stationarity circuit on the row prefix and retain any contiguous source slice. -/
abbrev stationarityScheduleRetaining (source : LayerSchedule)
    (q slots cols first base count width sideBase extra : ℕ) (active : ℕ → Bool) :
    LayerSchedule :=
  let worker := stationaritySchedule (stationarityRowsSource q slots)
    q slots cols first base count width active
  (stationarityRunRetaining source worker 0 sideBase extra).routeInto
    (bitSource (stationarityGradientPrefix q + extra)) (stationarityRetainingPack q worker.width)

/-- The stationarity schedule with a retained side segment has a directory from its inputs. -/
theorem stationarityScheduleRetaining_directory {source : List Bool → LayerSchedule}
    (hS : LayerDirectory source) {q slots cols first base count width sideBase extra : List
      Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat slots) (hc : UnaryFn cols) (hf : UnaryFn first)
    (hb : DirectoryNat base) (hn : DirectoryNat count) (hw : DirectoryNat width)
    (hSide : DirectoryNat sideBase) (hExtra : DirectoryNat extra)
    {active : List Bool → ℕ → Bool}
    (hInactive : ∀ {shape : List Bool → List Bool} {i : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat i → FPPred (fun x => active (shape x) (i x) = false)) :
    LayerDirectory (fun x => stationarityScheduleRetaining (source x) (q x) (slots x) (cols x)
      (first x) (base x) (count x) (width x) (sideBase x) (extra x) (active x)) := by
  let N := DirectoryNat.twoPow hq
  let P := N.mul N
  let rowWidth := (hs.add (DirectoryNat.constant 1)).mul P
  let worker := stationaritySchedule_directory (LayerDirectory.source rowWidth)
    hq hs hc hf hb hn hw hInactive
  let carried := stationarityRunRetaining_directory hS worker (DirectoryNat.constant 0) hSide hExtra
  apply carried.routeInto (LayerDirectory.source (P.add hExtra))
  intro shape layer wire hshape _ hi
  let p := P.comp hshape
  exact .branch (hi.lt p) (.copy hi) (.copy ((worker.width.comp hshape).add (hi.sub p)))

/-- The front prefix agrees with the independent stationarity circuit. -/
theorem stationarityScheduleRetaining_core (source : LayerSchedule)
    (q slots cols first base count width sideBase extra : ℕ) (active : ℕ → Bool)
    (input : Fin source.literalCount → Bool) (pos : Fin (stationarityGradientPrefix q)) :
    let S := stationarityScheduleRetaining source q slots cols first base count width sideBase extra
      active
    let W := stationaritySchedule (stationarityRowsSource q slots)
      q slots cols first base count width active
    S.contents input S.depth pos.val =
      W.contents (fun i => source.contents input source.depth (0 + i.val)) W.depth pos.val := by
  intro S W
  let C := stationarityRunRetaining source W 0 sideBase extra
  let T := bitSource (stationarityGradientPrefix q + extra)
  let route := stationarityRetainingPack q W.width
  let j : Fin T.literalCount := pos.castLE (Nat.le_add_right _ _)
  let k : Fin W.width := pos.castLE W.resultCount_le
  change (C.routeInto T route).contents input (C.routeInto T route).depth pos.val = _
  have h := congrFun (C.routeInto_contents T route input) pos.val
  rw [h]
  change T.contents _ 0 j.val = _
  rw [bitSource_contents _ j]
  change (stationarityRetainingPack q W.width pos.val).eval (C.contents input C.depth) = _
  dsimp only [stationarityRetainingPack]
  rw [ite_eq_left pos.isLt, AddressedGate.eval]
  exact stationarityRunRetaining_core source W 0 sideBase extra input k

/-- Saved atom bits are contiguous immediately after the polynomial prefix. -/
theorem stationarityScheduleRetaining_saved (source : LayerSchedule)
    (q slots cols first base count width sideBase extra : ℕ) (active : ℕ → Bool)
    (input : Fin source.literalCount → Bool) (i : Fin extra) :
    let S := stationarityScheduleRetaining source q slots cols first base count width sideBase extra
      active
    S.contents input S.depth (stationarityGradientPrefix q + i.val) =
      source.contents input source.depth (sideBase + i.val) := by
  intro S
  let P := stationarityGradientPrefix q
  let W := stationaritySchedule (stationarityRowsSource q slots) q slots cols first base count width
    active
  let C := stationarityRunRetaining source W 0 sideBase extra
  let T := bitSource (P + extra)
  let route := stationarityRetainingPack q W.width
  let j : Fin T.literalCount := ⟨P + i.val, Nat.add_lt_add_left i.isLt _⟩
  change (C.routeInto T route).contents input (C.routeInto T route).depth j.val = _
  rw [congrFun (C.routeInto_contents T route input) j.val, bitSource_contents _ j]
  change (stationarityRetainingPack q W.width (P + i.val)).eval
    (C.contents input C.depth) = _
  have h : ¬ P + i.val < P := not_lt_of_ge (Nat.le_add_right _ _)
  dsimp only [stationarityRetainingPack]
  rw [ite_eq_right h, Nat.add_sub_cancel_left, AddressedGate.eval]
  exact stationarityRunRetaining_saved source W 0 sideBase extra input i

/-- The coefficient prefix has the same integer meaning while the atoms remain available. -/
theorem stationarityScheduleRetaining_prefix {source : LayerSchedule}
    {q slots vars cols first base sampleBits : ℕ}
    (hq : 0 < q) (hb : 1 < base) (hC : base ^ vars + 1 ≤ 2 ^ q)
    (hSpatial : first + cols ≤ vars) (hShape : (slots + 1) * (slots + 1) ≤ 2 ^ q)
    (active : ℕ → Bool) (input : Fin source.literalCount → Bool) (sideBase extra : ℕ)
    (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ) (hp : ∀ row, (p row).totalDegree < base)
    (hRead : ∀ (row : Fin (slots + 1)) (pos : Fin (stationarityGradientPrefix q)),
      source.contents input source.depth (row.val * stationarityGradientPrefix q + pos.val) =
        polynomialPrefixBits (radixWordPolynomial base (p row)) pos)
    (pos : Fin (stationarityGradientPrefix q)) :
    let A := stationarityRowsGram first hSpatial active p
    let count := base ^ vars
    let width := integerGridDeterminantWidth count sampleBits
    let S := stationarityScheduleRetaining source q slots cols first base count width sideBase extra
      active
    (∀ i j, (A i j).totalDegree < base) →
    A.det.totalDegree < base →
    (∀ i : Fin count, |(radixMatrixSample base A (i.val : ℤ)).det| ≤ 2 ^ sampleBits) →
    fixedScaleDivisionCapacity (width + 1) width < 2 ^ q →
    S.contents input S.depth pos.val =
      polynomialPrefixBits (radixWordPolynomial base (stationarityRowsPolynomial first
        hSpatial active p))
        pos := by
  intro A count width S hA hDet hSample hWidth
  let R := stationarityRowsSource q slots
  let args (i : Fin R.literalCount) := source.contents input source.depth (0 + i.val)
  have hOperand (row : Fin (slots + 1)) (j : Fin (stationarityGradientPrefix q)) :
      R.contents args R.depth (row.val * stationarityGradientPrefix q + j.val) =
        polynomialPrefixBits (radixWordPolynomial base (p row)) j := by
    let addr : Fin R.literalCount := ⟨_, block_address_lt row j⟩
    change (bitSource _).contents args 0 addr.val = _
    rw [bitSource_contents args addr]
    change source.contents input source.depth (0 + addr.val) = _
    rw [Nat.zero_add]
    exact hRead row j
  refine (stationarityScheduleRetaining_core source q slots cols first base count width
    sideBase extra
    active input pos).trans ?_
  exact stationaritySchedule_prefix (source := R) hq hb hC hSpatial hShape active args p hp hOperand
    pos hA hDet hSample hWidth

end RelativizedClasses
