import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padded.GateLayout

/-! # Bound both parts of a widened wire before preparing a compact request -/

namespace RelativizedClasses

open Complexity Complexity.TM

namespace PaddedGateMachines

variable {family : List Bool → LayerSchedule}

/-- These are the six shared inputs offered by the padded directory front end. -/
def inputs (shape : List Bool) (layer wire : ℕ) (i : Fin 6) : List Bool :=
  if i = 0 then shape else if i = 1 then layer.bits else if i = 2 then wire.bits
  else if i = 3 then (family shape).width.bits
  else if i = 4 then directoryOldWidthClock family shape else [true]

/-- All scratch, including the original descriptor's separate allocation, starts blank. -/
structure Start (m : PaddedGateMachines family) (frame : MachineTapes m.count)
    (shape : List Bool) (layer wire : ℕ) : Prop where
  /-- Borrowed words from the raw query and compact shape fields. -/
  stored : ∀ i : Fin 6, frame.work (m.live (Fin.castLE (by decide : 6 ≤ 12) i)) =
    registerWord (inputs (family := family) shape layer wire i)
  /-- No scratch state crosses a query boundary. -/
  blank : ∀ i, 6 ≤ i.val → frame.work i = parkedBlank

/-- The split is padded to the number of significant bits in the original width. -/
def lowWord (shape : List Bool) (wire : ℕ) : List Bool :=
  addressAtWidth (family shape).width.size wire.bits

/-- A canonical address with a high part outside the cutoff cannot call the old descriptor. -/
def highWord (shape : List Bool) (wire : ℕ) : List Bool :=
  wire.bits.drop (family shape).width.size

/-- The comparison reads the old width and the low word at the same width. -/
def compareWord (shape : List Bool) (wire : ℕ) : List Bool :=
  binaryZipScan compareAddressDigit false (lowWord (family := family) shape wire)
    (family shape).width.bits

/-- The exact register state immediately before extracting the two last flags. -/
def afterCompare (m : PaddedGateMachines family) (first : MachineTapes m.count)
    (shape : List Bool) (wire : ℕ) : MachineTapes m.count :=
  ((first.setWork (m.live 6) (registerWord (lowWord (family := family) shape wire))).setWork
    (m.live 7)
    (registerWord (highWord (family := family) shape wire))).setWork (m.live 8)
      (registerWord (compareWord (family := family) shape wire))

/-- Cut and compare using sequential linear scans with exact advertised outputs. -/
theorem compare_between (m : PaddedGateMachines family) (shape : List Bool) (layer wire : ℕ)
    {inputLength cap : ℕ} (first : MachineTapes m.count)
    (ready : RegisterFrameReady first inputLength cap) (start : m.Start first shape layer wire)
    (wireFit : wire.bits.length + 2 ≤ cap) (cutFit : (family shape).width.size + 2 ≤ cap) :
    WorkspaceBetween
      (seqTM (embedWorkTM binaryCutTM m.cutSlots)
        (embedWorkTM (parkedBinaryScanTM compareAddressDigit false) m.compareSlots))
      first (m.afterCompare first shape wire) inputLength (4 * cap + 2) ∧
    RegisterFrameReady (m.afterCompare first shape wire) inputLength cap := by
  let clock := directoryOldWidthClock family shape
  let low := lowWord (family := family) shape wire
  let high := highWord (family := family) shape wire
  let split := (first.setWork (m.live 6) (registerWord low)).setWork (m.live 7) (registerWord high)
  have clockLen : clock.length = (family shape).width.size := by
    simp only [clock, directoryOldWidthClock, List.length_replicate]
  have raw := binaryCut_placed m.cutSlots first ready wire.bits clock (start.stored 2)
    (start.stored 4) (start.blank _ (by change 6 ≤ 0 + 6; decide))
    (start.blank _ (by change 6 ≤ 0 + 7; decide)) wireFit (by rw [clockLen]; exact cutFit)
  have cutLow : m.cutSlots 2 = m.live 6 := rfl
  have cutHigh : m.cutSlots 3 = m.live 7 := rfl
  have splitRun : WorkspaceBetween (embedWorkTM binaryCutTM m.cutSlots) first split
      inputLength (4 * cap + 2) ∧ RegisterFrameReady split inputLength cap := by
    simpa only [cutLow, cutHigh, clockLen, split, low, high, lowWord, highWord] using raw
  have savedLow : split.work (m.live 6) = registerWord low :=
    (MachineTapes.setWork_elsewhere _ (m.live_ne (by decide : (6 : Fin 12) ≠ 7)) _).trans
      (MachineTapes.setWork_at _ _ _)
  have other (i : Fin 12) (apart6 : i ≠ 6) (apart7 : i ≠ 7) :
      split.work (m.live i) = first.work (m.live i) :=
    (MachineTapes.setWork_elsewhere _ (m.live_ne apart7) _).trans
      (MachineTapes.setWork_elsewhere _ (m.live_ne apart6) _)
  have widthWord := (other 3 (by decide) (by decide)).trans (start.stored 3)
  have spare := (other 8 (by decide) (by decide)).trans (start.blank _ (by
    change 6 ≤ 0 + 8; decide))
  have lowLen : low.length = (family shape).width.bits.length := by
    rw [show low = addressAtWidth (family shape).width.size wire.bits from rfl, addressAtWidth_eq,
      Nat.length_toBitsLE, Nat.size_eq_bits_len]
  obtain ⟨compare, prepared, _⟩ := arithmeticCompare_placed m.compareSlots split splitRun.2
    low (family shape).width.bits lowLen savedLow widthWord spare (by
      simpa only [Nat.size_eq_bits_len] using cutFit)
  exact ⟨splitRun.1.seq_parked (by omega) (ready.markers.cfg _) splitRun.2.parked
    (compare.mono (by omega)), prepared⟩

end PaddedGateMachines

end RelativizedClasses
