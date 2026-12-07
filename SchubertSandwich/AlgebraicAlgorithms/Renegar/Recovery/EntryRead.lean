import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Entry

/-! # Entry semantics for the sign queries and their padding -/

namespace RelativizedClasses

open PolynomialSystems

/-- Pack the character inputs followed by the two activity bits and diagonal bit. -/
def recoveryEntryBits {k : ℕ} (s : Fin (2 ^ k) → SignType) (e : Fin (2 ^ k) → Fin 3)
    (pActive eActive diagonal : Bool) (i : Fin (recoveryEntrySchedule k).literalCount) : Bool :=
  let C := recoveryCharacterSchedule k
  if h : i.val < C.literalCount then recoveryCharacterInputs s e ⟨i.val, h⟩
  else if i.val = C.literalCount then pActive
  else if i.val = C.literalCount + 1 then eActive
  else diagonal

/-- The entry circuit returns the character sign when both sides are active and the identity-matrix
entry on padding. -/
theorem recoveryEntrySchedule_eval {k : ℕ} (s : Fin (2 ^ k) → SignType) (e : Fin (2 ^ k) → Fin 3)
    (pActive eActive diagonal : Bool) (b : Fin 2) :
    (recoveryEntrySchedule k).circuit.eval (recoveryEntryBits s e pActive eActive diagonal) b =
      sturmSignBit (if pActive && eActive then ∏ j, s j ^ (e j).val else if diagonal then 1
        else 0) b := by
  let C := recoveryCharacterSchedule k
  let S := bitSource (C.literalCount + 3)
  let T := recoveryCharacterFrame k
  let U := recoveryEntrySchedule k
  let input := recoveryEntryBits s e pActive eActive diagonal
  let read := T.contents input T.depth
  let z : SignType := ∏ j, s j ^ (e j).val
  have hArgs : (fun i : Fin C.literalCount => S.contents input S.depth i.val)
    = recoveryCharacterInputs s e := by
    funext j
    have hj : j.val < S.literalCount := j.isLt.trans_le (Nat.le_add_right _ _)
    rw [bitSource_contents (i := ⟨j.val, hj⟩)]
    exact dite_eq_left j.isLt
  have hz (j : Fin 2) : read j.val = sturmSignBit z j := by
    have h := sturmCarryFrame_read S C 3 (recoveryEntryCopyGate C.literalCount) input j
    change read j.val = C.circuit.eval _ j at h
    rw [h, hArgs, recoveryCharacterSchedule_eval]
  have hKeep (j : Fin 3) : read (C.width + j.val) = input ⟨C.literalCount + j.val, by
      exact Nat.add_lt_add_left j.isLt C.literalCount⟩ := by
    have h := sturmCarryFrame_retained S C 3 (recoveryEntryCopyGate C.literalCount) input j
    change read (C.width + j.val) = S.contents input S.depth (C.literalCount + j.val) at h
    rw [h, bitSource_contents (i := ⟨C.literalCount + j.val, Nat.add_lt_add_left j.isLt _⟩)]
  have hRestore :
      (fun i : Fin 5 => (recoveryEntryRoute C.width i.val).eval read) =
        recoveryEntryRestoreBits z pActive eActive diagonal := by
    funext i
    by_cases hi : i.val < 2
    · rw [recoveryEntryRoute, ite_eq_left hi, AddressedGate.eval, recoveryEntryRestoreBits,
      dite_eq_left hi]
      exact hz ⟨i.val, hi⟩
    · let j : Fin 3 := ⟨i.val - 2, by have := i.isLt; omega⟩
      rw [recoveryEntryRoute, ite_eq_right hi, AddressedGate.eval, recoveryEntryRestoreBits,
        dite_eq_right hi]
      change read (C.width + j.val) = _
      rw [hKeep]
      change recoveryEntryBits s e pActive eActive diagonal _ = _
      have hj : ¬ C.literalCount + j.val < C.literalCount := by omega
      unfold recoveryEntryBits
      rw [dite_eq_right hj]
      have h0 : C.literalCount + j.val = C.literalCount ↔ i.val = 2 := by dsimp only [j]; omega
      have h1 : C.literalCount + j.val = C.literalCount + 1 ↔ i.val = 3 := by dsimp only [j]; omega
      change (if C.literalCount + j.val = C.literalCount then pActive
        else if C.literalCount + j.val = C.literalCount + 1 then eActive else diagonal) =
        (if i.val = 2 then pActive else if i.val = 3 then eActive else diagonal)
      simp only [h0, h1]
  rw [U.eval_eq_contents input b]
  change (T.routeInto recoveryEntryRestore (recoveryEntryRoute C.width)).contents input
    U.depth b.val = _
  rw [T.routeInto_contents recoveryEntryRestore (recoveryEntryRoute C.width) input, hRestore]
  exact (recoveryEntryRestore.eval_eq_contents _ b).symm.trans
    (recoveryEntryRestore_eval z pActive eActive diagonal b)

end RelativizedClasses
