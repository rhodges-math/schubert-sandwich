import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory

/-! # The four Boolean fields used when concatenating signed summaries -/

namespace RelativizedClasses

open Complexity

/-- The two input records each give present, first, and last in that order. -/
def signSummaryFlagLoad (wire : ℕ) : AddressedGate :=
  if wire < 6 then .copy wire
  else if wire = 6 then .neg 0
  else if wire = 7 then .neg 3
  else if wire = 8 then .neg 2
  else if wire = 9 then .neg 4
  else .constant false

/-- Form the presence flag and the two alternatives of the endpoint and crossing tests. -/
def signSummaryFlagTerms : ℕ → AddressedGate
  | 0 => .disj 0 3
  | 1 => .conj 0 1
  | 2 => .conj 6 4
  | 3 => .conj 3 5
  | 4 => .conj 7 2
  | 5 => .conj 2 9
  | 6 => .conj 8 4
  | 7 => .conj 0 3
  | _ => .constant false

/-- Select the endpoint signs and record whether the intervening signs differ. -/
def signSummaryFlagCombine : ℕ → AddressedGate
  | 0 => .copy 0
  | 1 => .disj 1 2
  | 2 => .disj 3 4
  | 3 => .disj 5 6
  | 4 => .copy 7
  | _ => .constant false

/-- Omit a crossing if either record contains no sign. -/
def signSummaryFlagGate (layer wire : ℕ) : AddressedGate :=
  if layer = 0 then signSummaryFlagLoad wire
  else if layer = 1 then signSummaryFlagTerms wire
  else if layer = 2 then signSummaryFlagCombine wire
  else if wire < 3 then .copy wire
  else if wire = 3 then .conj 3 4
  else .constant false

/-- Four layers return presence, first and last signs, and the crossing flag. -/
abbrev signSummaryFlagSchedule : LayerSchedule where
  width := 10
  literalCount := 6
  resultCount := 4
  depth := 4
  literalCount_le := by decide
  resultCount_le := by decide
  gate := signSummaryFlagGate

/-- Presence is inherited, with the first nonempty left endpoint and last nonempty right
endpoint. -/
theorem signSummaryFlagSchedule_eval (flags : Fin 6 → Bool) :
    (signSummaryFlagSchedule.circuit.eval flags 0 = (flags 0 || flags 3)) ∧
    (signSummaryFlagSchedule.circuit.eval flags 1 = (if flags 0 then flags 1 else flags 4)) ∧
    (signSummaryFlagSchedule.circuit.eval flags 2 = (if flags 3 then flags 5 else flags 2)) ∧
    (signSummaryFlagSchedule.circuit.eval flags 3 = ((flags 0 && flags 3) && (flags 2 !=
      flags 4))) := by
  simp only [LayerSchedule.eval_eq_contents]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change ((flags 0 && flags 1) || (!flags 0 && flags 4)) = _
    cases flags 0 <;> simp
  · change ((flags 3 && flags 5) || (!flags 3 && flags 2)) = _
    cases flags 3 <;> simp
  · change (((flags 2 && !flags 4) || (!flags 2 && flags 4)) && (flags 0 && flags 3)) = _
    cases flags 0 <;> cases flags 3 <;> cases flags 2 <;> cases flags 4 <;> rfl

private theorem flagLoadDirectory {wire : List Bool → ℕ} (hw : DirectoryNat wire) :
    DirectoryGate (fun x => signSummaryFlagLoad (wire x)) := by
  let C := DirectoryNat.constant
  exact .branch (hw.lt (C 6)) (.copy hw) (.branch (hw.eq (C 6)) (.neg (C 0))
    (.branch (hw.eq (C 7)) (.neg (C 3)) (.branch (hw.eq (C 8)) (.neg (C 2))
      (.branch (hw.eq (C 9)) (.neg (C 4)) (DirectoryGate.constant false)))))

private theorem flagTermsDirectory {wire : List Bool → ℕ} (hw : DirectoryNat wire) :
    DirectoryGate (fun x => signSummaryFlagTerms (wire x)) := by
  let C := DirectoryNat.constant
  have h := DirectoryGate.branch (hw.eq (C 0)) (.disj (C 0) (C 3))
    (.branch (hw.eq (C 1)) (.conj (C 0) (C 1)) (.branch (hw.eq (C 2)) (.conj (C 6) (C 4))
      (.branch (hw.eq (C 3)) (.conj (C 3) (C 5)) (.branch (hw.eq (C 4)) (.conj (C 7) (C 2))
        (.branch (hw.eq (C 5)) (.conj (C 2) (C 9)) (.branch (hw.eq (C 6)) (.conj (C 8) (C 4))
          (.branch (hw.eq (C 7)) (.conj (C 0) (C 3)) (DirectoryGate.constant false))))))))
  apply h.equal
  intro x
  rcases wire x with (_ | _ | _ | _ | _ | _ | _ | _ | n) <;> rfl

private theorem flagCombineDirectory {wire : List Bool → ℕ} (hw : DirectoryNat wire) :
    DirectoryGate (fun x => signSummaryFlagCombine (wire x)) := by
  let C := DirectoryNat.constant
  have h := DirectoryGate.branch (hw.eq (C 0)) (.copy (C 0))
    (.branch (hw.eq (C 1)) (.disj (C 1) (C 2)) (.branch (hw.eq (C 2)) (.disj (C 3) (C 4))
      (.branch (hw.eq (C 3)) (.disj (C 5) (C 6)) (.branch (hw.eq (C 4)) (.copy (C 7))
        (DirectoryGate.constant false)))))
  apply h.equal
  intro x
  rcases wire x with (_ | _ | _ | _ | _ | n) <;> rfl

/-- The four layers have one fixed directory. -/
theorem signSummaryFlagDirectory : LayerDirectory (fun _ => signSummaryFlagSchedule) := by
  let C := DirectoryNat.constant
  refine ⟨C 6, C 4, C 4, C 10, ?_⟩
  intro shape layer wire _ hl hw
  exact .branch (hl.eq (C 0)) (flagLoadDirectory hw)
    (.branch (hl.eq (C 1)) (flagTermsDirectory hw) (.branch (hl.eq (C 2)) (flagCombineDirectory hw)
      (.branch (hw.lt (C 3)) (.copy hw) (.branch (hw.eq (C 3)) (.conj (C 3) (C 4))
        (DirectoryGate.constant false)))))

end RelativizedClasses
