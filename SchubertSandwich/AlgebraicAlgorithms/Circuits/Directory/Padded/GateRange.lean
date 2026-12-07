import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padded.GateCut

/-! # Exact range flags before entering the old gate descriptor -/

namespace RelativizedClasses

open Complexity Complexity.TM

namespace PaddedGateMachines

variable {family : List Bool → LayerSchedule}

/-- The high guard rejects an original-width overflow. -/
def highFlag (shape : List Bool) (wire : ℕ) : Bool :=
  decide (2 ^ (family shape).width.size ≤ wire)

/-- The low guard is a strict comparison with the original width. -/
def lowFlag (shape : List Bool) (wire : ℕ) : Bool :=
  decide (wire % 2 ^ (family shape).width.size < (family shape).width)

/-- The joint guard accepts exactly the original wire addresses. -/
theorem rangeAccept_iff (shape : List Bool) (wire : ℕ) :
    (!highFlag (family := family) shape wire && lowFlag (family := family) shape wire) = true ↔
      wire < (family shape).width := by
  have old : (family shape).width < 2 ^ (family shape).width.size := Nat.size_le.mp le_rfl
  unfold highFlag lowFlag
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ⟨high, low⟩
    rwa [Nat.mod_eq_of_lt (Nat.lt_of_not_ge high)] at low
  · intro valid
    have small := valid.trans old
    exact ⟨Nat.not_le_of_lt small, by rwa [Nat.mod_eq_of_lt small]⟩

/-- With the high guard clear the compact cut has exactly the original wire value. -/
theorem lowWord_value {shape : List Bool} {wire : ℕ} (inside : wire < (family shape).width) :
    Nat.fromBitsLE (lowWord (family := family) shape wire) = wire := by
  have old : (family shape).width < 2 ^ (family shape).width.size := Nat.size_le.mp le_rfl
  rw [lowWord, addressAtWidth_eq, Nat.fromBitsLE_bits, Nat.fromBitsLE_toBitsLE (inside.trans old)]

/-- Stable source words of a compact response, after the range flag dispatcher has advanced. -/
structure CompactReady (m : PaddedGateMachines family) (frame : MachineTapes m.count)
    (shape : List Bool) (layer wire : ℕ) : Prop where
  /-- Original shape is kept verbatim. -/
  shapeWord : frame.work (m.live 0) = registerWord shape
  /-- The layer remains within the original circuit. -/
  layerWord : frame.work (m.live 1) = registerWord layer.bits
  /-- Only the cut low word enters the original descriptor. -/
  wireWord : frame.work (m.live 6) = registerWord (lowWord (family := family) shape wire)
  /-- The instruction tag is written once when the compact packet is assembled. -/
  one : frame.work (m.live 5) = registerWord [true]
  /-- The two packed words and the final reply each occupy a fresh slot. -/
  requestBlank : ∀ i : Fin 12, 9 ≤ i.val → frame.work (m.live i) = parkedBlank
  /-- Nothing has run in the original descriptor's private area. -/
  privateBlank : ∀ j, frame.work (m.originalSlots j) = parkedBlank

/-- All live tapes other than the two histories lie outside the flag allocation. -/
theorem flagOutside_live (m : PaddedGateMachines family) (i : Fin 12) (no7 : i ≠ 7) (no8 : i ≠ 8) :
    m.live i ∉ Set.range m.flagSlots := by
  apply borrowTapes_outside
  · rintro ⟨j, eq⟩
    have same := m.live.injective eq
    fin_cases j
    · exact no7 same.symm
    · exact no8 same.symm
  · exact Or.inl (show 0 + i.val < 12 by simpa only [Nat.zero_add] using i.isLt)

/-- The two flag results sit strictly within the reserved intermediate range. -/
theorem flagBeforeOriginal (m : PaddedGateMachines family) (i : Fin (lastFlagPairCount m.flag)) :
    (m.flagSlots i).val < m.originalStart := by
  by_cases low : i.val < 2
  · rw [borrowTapes_input _ _ _ _ low]
    have fit := (historyCoordinates ⟨i.val, low⟩).isLt
    change 0 + (historyCoordinates ⟨i.val, low⟩).val < 12 + (lastFlagPairCount m.flag - 2)
    omega
  · rw [borrowTapes_scratch _ _ _ _ (by omega : 2 ≤ i.val)]
    have fit := i.isLt
    unfold originalStart
    omega

end PaddedGateMachines

end RelativizedClasses
