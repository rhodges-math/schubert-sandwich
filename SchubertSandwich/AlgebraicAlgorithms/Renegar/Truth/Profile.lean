import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.ChildFrame

/-! # The sign profile and retained Boolean program form the truth circuit input -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- A truth circuit reads one exact sign profile and then the original Boolean program. -/
def qeTruthInputBit {tests saved : ℕ} (profile : Fin tests → SignType)
    (metadata : Fin saved → Bool) (i : ℕ) : Bool :=
  if h : i < 1 + 2 * tests then qeRetainedRowBits profile ⟨i, h⟩
  else if hs : i - (1 + 2 * tests) < saved then metadata ⟨i - (1 + 2 * tests), hs⟩ else false

/-- The leading fields of a truth input encode the sign profile. -/
theorem qeTruthInputBit_sign {tests saved : ℕ} (profile : Fin tests → SignType)
    (metadata : Fin saved → Bool) (i : Fin (1 + 2 * tests)) :
    qeTruthInputBit profile metadata i.val = qeRetainedRowBits profile i := by
  rw [qeTruthInputBit, dite_eq_left i.isLt]

/-- The trailer of a truth input gives the retained metadata bits in order. -/
theorem qeTruthInputBit_metadata {tests saved : ℕ} (profile : Fin tests → SignType)
    (metadata : Fin saved → Bool) (i : Fin saved) :
    qeTruthInputBit profile metadata (1 + 2 * tests + i.val) = metadata i := by
  rw [qeTruthInputBit, dite_eq_right (not_lt_of_ge (Nat.le_add_right _ _)), Nat.add_sub_cancel_left,
    dite_eq_left i.isLt]

/-- Evaluate the preceding truth circuit on a selected row of the current chart bank. -/
abbrev qeChildTruthWorker (S previous : LayerSchedule) (m n d chartBase metadataBase row kept : ℕ) :
    LayerSchedule :=
  (qeChildFrame S m n d chartBase metadataBase row kept).routeInto previous AddressedGate.copy

/-- Combine the child input router with the directory of the preceding truth schedule. -/
theorem qeChildTruthWorker_directory {S previous : List Bool → LayerSchedule}
    (hS : LayerDirectory S)
    (hPrevious : LayerDirectory previous) {m n d chartBase metadataBase row kept : List Bool → ℕ}
    (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d)
    (hChart : DirectoryNat chartBase) (hMetadata : DirectoryNat metadataBase) (hRow
      : DirectoryNat row)
    (hKept : DirectoryNat kept) :
    LayerDirectory (fun x => qeChildTruthWorker (S x) (previous x) (m x) (n x) (d x)
      (chartBase x) (metadataBase x) (row x) (kept x)) :=
  (qeChildFrame_directory hS hm hn hd hChart hMetadata hRow hKept).routeInto hPrevious
    (fun _ _ hi => .copy hi)

/-- The child output equals the preceding truth schedule on the selected profile and metadata. -/
theorem qeChildTruthWorker_bit (S previous : LayerSchedule) (m n d chartBase metadataBase
    row kept : ℕ)
    (input : Fin S.literalCount → Bool) (profile : Fin m → SignType) (metadata : Fin kept → Bool)
    (hCount : previous.literalCount = 1 + 2 * m + kept)
    (hFlags : ∀ i : Fin m,
      SturmProjectionSignAt (S.contents input S.depth) (chartBase + row * samplingTruthFoldStride
        m n d)
        (sampleFactorBound n d + 3 + i.val) (profile i))
    (hMeta : ∀ i : Fin kept, S.contents input S.depth (metadataBase + i.val) = metadata i) :
    let T := qeChildTruthWorker S previous m n d chartBase metadataBase row kept
    T.contents input T.depth 0 =
      previous.contents (fun i => qeTruthInputBit profile metadata i.val) previous.depth 0 := by
  intro T
  let P := qeChildFrame S m n d chartBase metadataBase row kept
  have hInput (i : Fin previous.literalCount) :
      P.contents input P.depth i.val = qeTruthInputBit profile metadata i.val := by
    by_cases h : i.val < 1 + 2 * m
    · let j : Fin (1 + 2 * m) := ⟨i.val, h⟩
      exact (qeChildFrame_profile S m n d chartBase metadataBase row kept input profile
        hFlags j).trans
        (qeTruthInputBit_sign profile metadata j).symm
    · let j : Fin kept := ⟨i.val - (1 + 2 * m), by
        have hi := (i.cast hCount).isLt
        change i.val < 1 + 2 * m + kept at hi
        omega⟩
      have hj : 1 + 2 * m + j.val = i.val := by dsimp only [j]; omega
      rw [← hj]
      exact (qeChildFrame_metadata S m n d chartBase metadataBase row kept input j).trans
        ((hMeta j).trans (qeTruthInputBit_metadata profile metadata j).symm)
  change (P.routeInto previous .copy).contents input _ 0 = _
  rw [LayerSchedule.routeInto_contents]
  exact congrArg (fun bits => previous.contents bits previous.depth 0) (funext hInput)

end RelativizedClasses
