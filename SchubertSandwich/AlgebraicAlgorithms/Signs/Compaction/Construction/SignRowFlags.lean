import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignIntegerRows

/-! # Route occupied columns into the rank computations -/

namespace RelativizedClasses

open Complexity

/-- Keep the integer query matrix while testing the signed moment columns. -/
abbrev signColumnFlagFrame (q m : ℕ) : LayerSchedule :=
  let C := signCramerFlags q m
  (signCramerSource q).routeInto (C.carryAlong (matrixBitWidth q))
    (C.carryRoute AddressedGate.copy AddressedGate.copy)

/-- The parallel Gram tests read the original matrix and the Cramer flags together. -/
def signRowFlagRoute (q m i : ℕ) : AddressedGate :=
  if i < matrixBitWidth q then .copy ((signCramerFlags q m).width + i)
  else .copy (i - matrixBitWidth q)

/-- Use the Cramer occupancy flags to restrict the columns and select the rows that increase prefix
rank. -/
abbrev signRowFlags (q m : ℕ) : LayerSchedule :=
  (signColumnFlagFrame q m).routeInto (signRetainedRows q m) (signRowFlagRoute q m)

/-- The matrix-and-moments source produces the canonical row flags directly. -/
theorem signRowFlags_eval {q m : ℕ} (A : MatrixWord q) (b : Fin (2 ^ q) → ZMod (2 ^ (2 ^ q)))
    (slot : Fin (2 ^ q)) :
    let input := signCramerInputs A b
    let keep := (signCramerFlags q m).circuit.eval input
    (signRowFlags q m).circuit.eval input slot =
      (signRetainedRows q m).circuit.eval (signPrefixInputs A keep) slot := by
  intro input keep
  let C := signCramerFlags q m
  let R := signRetainedRows q m
  have hFrame :
      (signColumnFlagFrame q m).contents input (signColumnFlagFrame q m).depth =
      (C.carryAlong (matrixBitWidth q)).contents (C.carryInputs input (matrixWordBits A))
        C.depth := by
    have hCore : (fun i : Fin C.literalCount => (AddressedGate.copy i.val).eval
        ((signCramerSource q).contents input 0)) = input :=
      funext (bitSource_contents input)
    have hHold : (fun i : Fin (matrixBitWidth q) => (AddressedGate.copy i.val).eval
        ((signCramerSource q).contents input 0)) = matrixWordBits A := by
      funext i
      rw [AddressedGate.eval, bitSource_contents
        (i := ⟨i.val, i.isLt.trans_le (Nat.le_add_right _ _)⟩)]
      exact dite_eq_left i.isLt
    rw [LayerSchedule.routeCarryAlong_contents, hCore, hHold]
  rw [(signRowFlags q m).eval_eq_contents, LayerSchedule.routeInto_contents, hFrame]
  have hArgs : (fun i : Fin R.literalCount => (signRowFlagRoute q m i.val).eval
      ((C.carryAlong (matrixBitWidth q)).contents (C.carryInputs input (matrixWordBits A))
        C.depth)) =
      signPrefixInputs A keep := by
    funext i
    by_cases hi : i.val < matrixBitWidth q
    · rw [signRowFlagRoute, ite_eq_left hi, AddressedGate.eval,
        C.carryAlong_retained input (matrixWordBits A) le_rfl ⟨i.val, hi⟩,
        signPrefixInputs, dite_eq_left hi]
    · let j : Fin (2 ^ q) := ⟨i.val - matrixBitWidth q, by
        have hb := i.isLt
        change i.val < matrixBitWidth q + 2 ^ q at hb
        omega⟩
      rw [signRowFlagRoute, ite_eq_right hi, AddressedGate.eval, signPrefixInputs, dite_eq_right hi]
      exact (C.carryAlong_core input (matrixWordBits A) (j.isLt.trans_le C.resultCount_le)).trans
        (C.eval_eq_contents input j).symm
  rw [hArgs, ← R.eval_eq_contents]

/-- The complete row-flag schedule derives its occupied columns from the moment bank. -/
theorem signRowFlags_occupied {q m n W : ℕ} (h : m + 1 ≤ 2 ^ q)
    (A : Matrix (Fin m) (Fin m) ℤ) (b : Fin m → ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ W)
    (hbits : (m + (m + 2 * W) + 1) * m + 1 < 2 ^ q)
    (slot : Fin (2 ^ q)) :
    let hm := (Nat.le_succ m).trans h
    let input := signCramerInputs (integerMatrixWord hm A) (paddedSignMoments b)
    let keep := (signCramerFlags q m).circuit.eval input
    ∀ columns : Fin n ≃ {j : Fin m // keep (Fin.castLE hm j) = true},
      (signRowFlags q m).circuit.eval input slot =
      if hi : slot.val < m then
        @decide (PolynomialSystems.retainQueryRow
          ((A.map (Int.castRingHom ℚ)).submatrix id (Subtype.val ∘ columns))
          ⟨slot.val, hi⟩) (Classical.propDecidable _)
      else false := by
  intro hm input keep columns
  exact (signRowFlags_eval (integerMatrixWord hm A) (paddedSignMoments b) slot).trans
    (signRetainedRows_occupied h A keep columns hA hbits slot)

/-- Compose the directory for Cramer occupancy with the directory for selecting rank-increasing
query rows. -/
theorem signRowFlagsDirectory {q m : List Bool → ℕ} (hq : UnaryFn q) (hm : DirectoryNat m) :
    LayerDirectory (fun x => signRowFlags (q x) (m x)) := by
  let n := DirectoryNat.twoPow hq
  let s := n.mul n
  let w := s.mul n
  let C := signCramerFlagsDirectory hq hm
  have hf : LayerDirectory (fun x => signColumnFlagFrame (q x) (m x)) :=
    (LayerDirectory.source (w.add s)).routeCarryAlong C w
      (fun _ _ hi => .copy hi) (fun _ _ hi => .copy hi)
  apply hf.routeInto (signRetainedRowsDirectory hq hm)
  intro shape layer wire hs _ hi
  let offset := w.comp hs
  exact .branch (hi.lt offset) (.copy ((C.width.comp hs).add hi)) (.copy (hi.sub offset))

end RelativizedClasses
