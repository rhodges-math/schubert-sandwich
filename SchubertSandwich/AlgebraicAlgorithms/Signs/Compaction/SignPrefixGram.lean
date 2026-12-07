import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignPrefixMatrices
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs

/-! # Gram products of the masked prefixes -/

namespace RelativizedClasses

open Matrix Complexity

/-- Read the transpose address of one bit inside a square matrix. -/
def signTransposeAddress (q i : ℕ) : ℕ :=
  let n := 2 ^ q
  let cell := i / n
  (cell % n * n + cell / n) * n + i % n

private theorem signTransposeAddress_term {q : ℕ} (r c b : Fin (2 ^ q)) :
    signTransposeAddress q (matrixTerm r c b).val = (matrixTerm c r b).val := by
  have h₀ : (matrixTerm r c b).val / 2 ^ q = (matrixCell r c).val :=
    block_address_div (matrixCell r c) b
  have h₁ : (matrixTerm r c b).val % 2 ^ q = b.val := block_address_mod (matrixCell r c) b
  have h₂ : (matrixCell r c).val / 2 ^ q = r.val := block_address_div r c
  have h₃ : (matrixCell r c).val % 2 ^ q = c.val := block_address_mod r c
  rw [signTransposeAddress, h₀, h₁, h₂, h₃]
  rfl

/-- Present the transposed prefix as the first operand and the same prefix as the second. -/
def signPrefixGramRoute (q wire : ℕ) : AddressedGate :=
  let W := matrixBitWidth q
  let S := (flatMatrixProduct q).width
  let k := wire / S
  let i := wire % S
  if i < W then .copy (k * W + signTransposeAddress q i)
  else if i < 2 * W then .copy (k * W + (i - W)) else .constant false

/-- Form the Gram matrix of every masked row prefix in parallel by multiplying its transpose by the
prefix. -/
abbrev signPrefixGramBank (q m : ℕ) : LayerSchedule :=
  (signPrefixMatrixBank q m).routeInto ((flatMatrixProduct q).replicate (2 ^ q))
    (signPrefixGramRoute q)

private theorem signPrefixMatrixBank_read {q m : ℕ} (A : MatrixWord q)
    (keep : Fin (2 ^ q) → Bool) (k : Fin (2 ^ q)) (i : Fin (matrixBitWidth q)) :
    (signPrefixMatrixBank q m).contents (signPrefixInputs A keep)
      (signPrefixMatrixBank q m).depth (k.val * matrixBitWidth q + i.val) =
    matrixWordBits (signPrefixMatrix m k.val A keep) i := by
  obtain ⟨r, c, b, rfl⟩ := exists_matrixTerm i
  rw [matrixWordBits_term]
  exact signPrefixMatrixBank_bit A keep k r c b

private theorem signPrefixMatrixBank_readTranspose {q m : ℕ} (A : MatrixWord q)
    (keep : Fin (2 ^ q) → Bool) (k : Fin (2 ^ q)) (i : Fin (matrixBitWidth q)) :
    (signPrefixMatrixBank q m).contents (signPrefixInputs A keep)
      (signPrefixMatrixBank q m).depth (k.val * matrixBitWidth q + signTransposeAddress q i.val) =
    matrixWordBits (signPrefixMatrix m k.val A keep).transpose i := by
  obtain ⟨r, c, b, rfl⟩ := exists_matrixTerm i
  rw [matrixWordBits_term, Matrix.transpose_apply, signTransposeAddress_term]
  exact signPrefixMatrixBank_bit A keep k c r b

private def signPrefixGramOperand {q m : ℕ} (A : MatrixWord q)
    (keep : Fin (2 ^ q) → Bool) (k : Fin (2 ^ q)) :
    Fin (flatMatrixProduct q).literalCount → Bool :=
  let B := signPrefixMatrix m k.val A keep
  binaryBitInputs (s := flatMatrixProduct q) rfl (matrixWordBits B.transpose) (matrixWordBits B)

private theorem signPrefixGramRoute_pack {q m : ℕ} (A : MatrixWord q) (keep : Fin (2 ^ q) → Bool) :
    let P := flatMatrixProduct q
    let S := signPrefixMatrixBank q m
    (fun i : Fin (P.replicate (2 ^ q)).literalCount =>
      (signPrefixGramRoute q i.val).eval (S.contents (signPrefixInputs A keep) S.depth)) =
      P.packBlocks (signPrefixGramOperand (m := m) A keep) := by
  intro P S
  funext wire
  obtain ⟨k, i, hi⟩ := exists_block_address wire
  simp only [LayerSchedule.packBlocks, hi, block_address_div k i, block_address_mod k i]
  have hd : (k.val * P.width + i.val) / (flatMatrixProduct q).width = k.val := block_address_div k i
  have hm : (k.val * P.width + i.val) % (flatMatrixProduct q).width = i.val := block_address_mod k i
  change (signPrefixGramRoute q (k.val * P.width + i.val)).eval
    (S.contents (signPrefixInputs A keep) S.depth) =
    (if h : i.val < P.literalCount then signPrefixGramOperand (m := m) A keep k ⟨i.val,
      h⟩ else false)
  rw [signPrefixGramRoute, hd, hm]
  by_cases h : i.val < matrixBitWidth q
  · have hp : i.val < P.literalCount := h.trans_le (Nat.le_mul_of_pos_left _ (by decide))
    rw [ite_eq_left h, dite_eq_left hp, AddressedGate.eval]
    change _ = (if x : i.val < matrixBitWidth q then
      matrixWordBits (signPrefixMatrix m k.val A keep).transpose ⟨i.val, x⟩
      else matrixWordBits (signPrefixMatrix m k.val A keep) ⟨i.val - matrixBitWidth q, by
        change i.val < 2 * matrixBitWidth q at hp
        omega⟩)
    rw [dite_eq_left h]
    exact signPrefixMatrixBank_readTranspose A keep k ⟨i.val, h⟩
  · rw [ite_eq_right h]
    by_cases hp : i.val < 2 * matrixBitWidth q
    · rw [ite_eq_left hp, dite_eq_left (show i.val < P.literalCount from hp), AddressedGate.eval]
      simp only [signPrefixGramOperand, binaryBitInputs, carryInputs, Fin.val_cast, dite_eq_right h]
      exact signPrefixMatrixBank_read A keep k ⟨i.val - matrixBitWidth q, by omega⟩
    · rw [ite_eq_right hp, dite_eq_right (show ¬ i.val < P.literalCount from hp),
      AddressedGate.eval]

/-- Each Gram block returns the exact modular product of the transpose and the prefix. -/
theorem signPrefixGramBank_bit {q m : ℕ} (A : MatrixWord q) (keep : Fin (2 ^ q) → Bool)
    (k : Fin (2 ^ q)) (i : Fin (matrixBitWidth q)) :
    (signPrefixGramBank q m).contents (signPrefixInputs A keep)
      (signPrefixGramBank q m).depth (k.val * (flatMatrixProduct q).width + i.val) =
      let B := signPrefixMatrix m k.val A keep
      matrixWordBits (B.transpose * B) i := by
  let P := flatMatrixProduct q
  let j : Fin P.width := i.castLE P.resultCount_le
  rw [LayerSchedule.routeInto_contents, signPrefixGramRoute_pack]
  change (P.replicate (2 ^ q)).contents (P.packBlocks (signPrefixGramOperand (m := m) A keep))
    P.depth (k.val * P.width + j.val) = _
  rw [P.replicate_contents _ P.depth k j]
  change P.contents _ P.depth i.val = _
  rw [← P.eval_eq_contents _ i]
  exact flatMatrixProduct_eval _ _ i

/-- The parallel Gram computation has a polynomial-time directory on the prefix matrix bank. -/
theorem signPrefixGramBankDirectory {q m : List Bool → ℕ} (hq : UnaryFn q) (hm : DirectoryNat m) :
    LayerDirectory (fun x => signPrefixGramBank (q x) (m x)) := by
  let n := DirectoryNat.twoPow hq
  let w := (n.mul n).mul n
  let P := PolynomialSystems.Berkowitz.flatMatrixProductDirectory hq
  apply (signPrefixMatrixBankDirectory hq hm).routeInto (P.replicate n)
  intro shape layer wire hs _ hw
  let s := n.comp hs
  let W := w.comp hs
  let U := P.width.comp hs
  let k := hw.div U
  let i := hw.mod U
  let cell := i.div s
  let tr := (((cell.mod s).mul s).add (cell.div s)).mul s |>.add (i.mod s)
  let base := k.mul W
  exact .branch (i.lt W) (.copy (base.add tr))
    (.branch (i.lt ((DirectoryNat.constant 2).mul W)) (.copy (base.add (i.sub W)))
      (DirectoryGate.constant false))

end RelativizedClasses
