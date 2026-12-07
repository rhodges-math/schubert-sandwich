import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.DenseCharacteristicWords

/-! # Masked row prefixes of a candidate matrix -/

namespace RelativizedClasses

open Matrix Complexity

/-- The sign matrix is followed by the column flags. -/
abbrev signPrefixSource (q : ℕ) : LayerSchedule := bitSource (matrixBitWidth q + 2 ^ q)

/-- Pack the square matrix and the column flags. -/
def signPrefixInputs {q : ℕ} (A : MatrixWord q) (keep : Fin (2 ^ q) → Bool)
    (i : Fin (signPrefixSource q).literalCount) : Bool :=
  if h : i.val < matrixBitWidth q then matrixWordBits A ⟨i.val, h⟩
  else keep ⟨i.val - matrixBitWidth q, by
    have hb := i.isLt
    change i.val < matrixBitWidth q + 2 ^ q at hb
    omega⟩

/-- Each row prefix has zeros outside the selected columns and its leading rows. -/
def signPrefixMatrix {q : ℕ} (m k : ℕ) (A : MatrixWord q) (keep : Fin (2 ^ q) → Bool) :
    MatrixWord q := Matrix.of fun i j =>
  if i.val < m ∧ j.val < m ∧ i.val < k ∧ keep j = true then A i j else 0

/-- A masked word is either copied with its column flag or set to zero by an address bound. -/
def signPrefixMaskRoute (q m wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let width := matrixBitWidth q
  let k := wire / width
  let inside := wire % width
  let cell := inside / n
  let r := cell / n
  let c := cell % n
  if r < m ∧ c < m ∧ r < k then .conj inside (width + c) else .constant false

/-- Lay out one masked matrix for every prefix, in ascending prefix order. -/
abbrev signPrefixMatrixBank (q m : ℕ) : LayerSchedule :=
  (signPrefixSource q).routeInto (bitSource (2 ^ q * matrixBitWidth q)) (signPrefixMaskRoute q m)

private theorem signPrefixInputs_entry {q : ℕ} (A : MatrixWord q) (keep : Fin (2 ^ q) → Bool)
    (r c b : Fin (2 ^ q)) :
    (signPrefixSource q).contents (signPrefixInputs A keep) 0 (matrixTerm r c b).val =
      modularBit (A r c) b := by
  let i := matrixTerm r c b
  let j : Fin (signPrefixSource q).literalCount :=
    ⟨i.val, i.isLt.trans_le (Nat.le_add_right _ _)⟩
  rw [bitSource_contents (i := j)]
  exact (dite_eq_left i.isLt).trans (matrixWordBits_term A r c b)

private theorem signPrefixInputs_keep {q : ℕ} (A : MatrixWord q) (keep : Fin (2 ^ q) → Bool)
    (c : Fin (2 ^ q)) :
    (signPrefixSource q).contents (signPrefixInputs A keep) 0 (matrixBitWidth q + c.val) =
      keep c := by
  rw [bitSource_contents (i := ⟨_, Nat.add_lt_add_left c.isLt _⟩)]
  simp only [signPrefixInputs, dite_eq_right (by omega :
    ¬ matrixBitWidth q + c.val < matrixBitWidth q), Nat.add_sub_cancel_left]

/-- The prefix bank returns the exact leading block and column mask at each address. -/
theorem signPrefixMatrixBank_bit {q m : ℕ} (A : MatrixWord q) (keep : Fin (2 ^ q) → Bool)
    (k r c b : Fin (2 ^ q)) :
    (signPrefixMatrixBank q m).contents (signPrefixInputs A keep)
      (signPrefixMatrixBank q m).depth (k.val * matrixBitWidth q + (matrixTerm r c b).val) =
      modularBit (signPrefixMatrix m k.val A keep r c) b := by
  let t := matrixTerm r c b
  let i : Fin (2 ^ q * matrixBitWidth q) := ⟨k.val * matrixBitWidth q + t.val, block_address_lt k t⟩
  rw [LayerSchedule.routeInto_contents, bitSource_contents (i := i)]
  have hd : t.val / 2 ^ q = (matrixCell r c).val := block_address_div (matrixCell r c) b
  simp only [signPrefixMaskRoute, i, block_address_div k t, block_address_mod k t, hd,
    matrixCell, block_address_div r c, block_address_mod r c, signPrefixMatrix, Matrix.of_apply]
  by_cases hm : r.val < m ∧ c.val < m ∧ r.val < k.val
  · rw [ite_eq_left hm, AddressedGate.eval, signPrefixInputs_entry, signPrefixInputs_keep]
    cases keep c
    · simp [modularBit]
    · simp [hm.1, hm.2.1, hm.2.2]
  · have hn : ¬(r.val < m ∧ c.val < m ∧ r.val < k.val ∧ keep c = true) :=
      fun h => hm ⟨h.1, h.2.1, h.2.2.1⟩
    simp only [hm, hn, ite_false, AddressedGate.eval, modularBit, ZMod.val_zero, Nat.zero_testBit]

/-- The masked prefix matrices have a polynomial-time directory given the word exponent and active
matrix dimension. -/
theorem signPrefixMatrixBankDirectory {q m : List Bool → ℕ} (hq : UnaryFn q) (hm : DirectoryNat m) :
    LayerDirectory (fun x => signPrefixMatrixBank (q x) (m x)) := by
  let n := DirectoryNat.twoPow hq
  let w := (n.mul n).mul n
  apply (LayerDirectory.source (w.add n)).routeInto (LayerDirectory.source (n.mul w))
  intro shape layer wire hs _ hw
  let s := n.comp hs
  let width := w.comp hs
  let localBit := hw.mod width
  let cell := localBit.div s
  let r := cell.div s
  let c := cell.mod s
  let d := hm.comp hs
  exact .branch ((r.lt d).and ((c.lt d).and (r.lt (hw.div width))))
    (.conj localBit (width.add c)) (DirectoryGate.constant false)

end RelativizedClasses
