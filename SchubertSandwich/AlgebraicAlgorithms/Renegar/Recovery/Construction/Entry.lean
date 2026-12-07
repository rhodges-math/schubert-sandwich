import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Character
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Guards

/-! # An entry of the live character matrix, with identity padding -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The appended bits are the pattern and query activities, followed by the diagonal test. -/
def recoveryEntryCopyGate (width i : ℕ) : AddressedGate := .copy (width + i)

/-- Return the active character or, on the padding, the corresponding identity entry. -/
def recoveryEntryRestoreGate (layer wire : ℕ) : AddressedGate :=
  if layer = 0 then
    if wire = 0 then .conj 2 3
    else if wire = 1 then .copy 0
    else if wire = 2 then .copy 1
    else .copy 4
  else if layer = 1 then
    if wire = 0 then .conj 0 1
    else if wire = 1 then .conj 0 2
    else if wire = 2 then .neg 0
    else .copy 3
  else if layer = 2 then
    if wire < 2 then .copy wire else .conj 2 3
  else if wire = 0 then .disj 0 2 else .disj 1 2

/-- Restore a padded matrix entry from its computed sign, two activity bits and a diagonal flag. -/
abbrev recoveryEntryRestore : LayerSchedule where
  literalCount := 5
  resultCount := 2
  width := 5
  depth := 4
  literalCount_le := le_rfl
  resultCount_le := by decide
  gate := recoveryEntryRestoreGate

/-- Encode a sign in two bits followed by the pattern, exponent and diagonal flags. -/
def recoveryEntryRestoreBits (s : SignType) (p e diagonal : Bool) (i : Fin 5) : Bool :=
  if h : i.val < 2 then sturmSignBit s ⟨i.val, h⟩
  else if i.val = 2 then p else if i.val = 3 then e else diagonal

/-- An active matrix entry keeps its sign. An inactive diagonal becomes one and any other inactive
entry becomes zero. -/
theorem recoveryEntryRestore_eval (s : SignType) (p e diagonal : Bool) (bit : Fin 2) :
    recoveryEntryRestore.circuit.eval (recoveryEntryRestoreBits s p e diagonal) bit =
      sturmSignBit (if p && e then s else if diagonal then 1 else 0) bit := by
  cases s <;> cases p <;> cases e <;> cases diagonal <;> fin_cases bit <;> decide

/-- The fixed matrix-entry restoration circuit has a polynomial-time directory. -/
theorem recoveryEntryRestoreDirectory : LayerDirectory (fun _ => recoveryEntryRestore) := by
  let c := DirectoryNat.constant
  refine ⟨c 5, c 2, c 4, c 5, ?_⟩
  intro shape layer wire _ hr hi
  let h0 := hi.eq (c 0)
  let h1 := hi.eq (c 1)
  let h2 := hi.eq (c 2)
  exact .branch (hr.eq (c 0))
    (.branch h0 (.conj (c 2) (c 3)) (.branch h1 (.copy (c 0)) (.branch h2 (.copy (c 1))
      (.copy (c 4)))))
    (.branch (hr.eq (c 1))
      (.branch h0 (.conj (c 0) (c 1)) (.branch h1 (.conj (c 0) (c 2)) (.branch h2 (.neg (c 0))
        (.copy (c 3)))))
      (.branch (hr.eq (c 2)) (.branch (hi.lt (c 2)) (.copy hi) (.conj (c 2) (c 3)))
        (.branch h0 (.disj (c 0) (c 2)) (.disj (c 1) (c 2)))))

/-- Compute the character sign while retaining the three matrix-entry padding flags. -/
abbrev recoveryCharacterFrame (k : ℕ) : LayerSchedule :=
  let W := recoveryCharacterSchedule k
  sturmCarryFrame (bitSource (W.literalCount + 3)) W 3 (recoveryEntryCopyGate W.literalCount)

/-- Load the two computed sign bits and the three retained padding flags into the restoration
circuit. -/
def recoveryEntryRoute (offset wire : ℕ) : AddressedGate :=
  if wire < 2 then .copy wire else .copy (offset + (wire - 2))

/-- One entry reads a packed column pattern and row exponent, with the two activity bits. -/
abbrev recoveryEntrySchedule (k : ℕ) : LayerSchedule :=
  (recoveryCharacterFrame k).routeInto recoveryEntryRestore
    (recoveryEntryRoute (recoveryCharacterSchedule k).width)

/-- The character-entry schedule has a polynomial-time directory from its exponent. -/
theorem recoveryEntryScheduleDirectory {k : List Bool → ℕ} (hk : UnaryFn k) :
    LayerDirectory (fun x => recoveryEntrySchedule (k x)) := by
  let W := recoveryCharacterScheduleDirectory hk
  let S := LayerDirectory.source (W.literalCount.add (.constant 3))
  have F : LayerDirectory (fun x => recoveryCharacterFrame (k x)) :=
    S.routeCarryAlong W (.constant 3) (fun _ _ hw => .copy hw)
      (fun hs _ hw => .copy ((W.literalCount.comp hs).add hw))
  apply F.routeInto recoveryEntryRestoreDirectory
  intro shape layer wire hs _ hw
  exact .branch (hw.lt (.constant 2)) (.copy hw) (.copy ((W.width.comp hs).add (hw.sub
    (.constant 2))))

end RelativizedClasses
