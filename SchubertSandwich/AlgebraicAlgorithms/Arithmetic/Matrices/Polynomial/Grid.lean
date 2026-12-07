import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.PolynomialGrid
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.Directory

/-! # Transpose the entry-evaluation bank into independent determinant inputs -/

namespace RelativizedClasses

open Matrix PolynomialSystems.Berkowitz
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- A square matrix of order `2 ^ q` with univariate modular polynomial entries. -/
abbrev PolynomialMatrixWord (q : ℕ) := Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) (Word q)[X]

/-- Each matrix cell is evaluated at all grid points in its own block. -/
abbrev polynomialMatrixGrid (q : ℕ) : LayerSchedule :=
  (integerPolynomialGrid q).replicate (2 ^ q * 2 ^ q)

/-- Pack one dense polynomial coefficient prefix for each matrix cell in row-major order. -/
def polynomialMatrixGridInputs {q : ℕ} (A : PolynomialMatrixWord q) :
    Fin (polynomialMatrixGrid q).literalCount → Bool :=
  (integerPolynomialGrid q).packBlocks (fun cell : Fin (2 ^ q * 2 ^ q) =>
    polynomialPrefixBits (A ⟨cell.val / 2 ^ q, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos
      _)).mpr cell.isLt⟩
      ⟨cell.val % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos _)⟩))

private theorem polynomialMatrixGrid_read {q : ℕ} (hq : 0 < q) (A : PolynomialMatrixWord q)
    (hp : ∀ i j, (A i j).natDegree < 2 ^ q) (sample i j bit : Fin (2 ^ q)) :
    (polynomialMatrixGrid q).contents (polynomialMatrixGridInputs A) (polynomialMatrixGrid q).depth
      ((matrixCell i j).val * (integerPolynomialGrid q).width +
        (sample.val * (polynomialEvalSchedule q).width + bit.val)) =
        modularBit ((A i j).eval (sample.val : Word q)) bit := by
  let E := polynomialEvalSchedule q
  let G := integerPolynomialGrid q
  have hE : 2 ^ q ≤ E.width :=
    (wordSumSchedule q).resultCount_le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) |>.trans
      (le_max_right _ _)
  let k : Fin E.width := bit.castLE hE
  let v : Fin G.width :=
    ⟨sample.val * E.width + k.val, (block_address_lt sample k).trans_le (le_max_right _ _)⟩
  let c := matrixCell i j
  let row (cell : Fin (2 ^ q * 2 ^ q)) : Fin (2 ^ q) :=
    ⟨cell.val / 2 ^ q, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr cell.isLt⟩
  let col (cell : Fin (2 ^ q * 2 ^ q)) : Fin (2 ^ q) :=
    ⟨cell.val % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let args : Fin (2 ^ q * 2 ^ q) → Fin G.literalCount → Bool :=
    fun cell => polynomialPrefixBits (A (row cell) (col cell))
  change (G.replicate _).contents (G.packBlocks args) G.depth (c.val * G.width + v.val) = _
  refine (G.replicate_contents args G.depth c v).trans ?_
  have hi : (⟨c.val / 2 ^ q, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr c.isLt⟩ :
      Fin (2 ^ q)) = i := Fin.ext (block_address_div i j)
  have hj : (⟨c.val % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ q)) = j :=
    Fin.ext (block_address_mod i j)
  change row c = i at hi
  change col c = j at hj
  change G.contents (polynomialPrefixBits (A (row c) (col c))) G.depth v.val = _
  rw [hi, hj]
  exact integerPolynomialGrid_contents hq (A i j) (hp i j) sample bit

/-- The determinant slots are indexed in sample order. -/
def polynomialMatrixDeterminantRoute (q n wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let width := (berkowitzDeterminantSchedule q n).width
  let bit := wire % width
  if bit < (N * N) * N then
    .copy ((bit / N) * (integerPolynomialGrid q).width +
      (wire / width * (polynomialEvalSchedule q).width + bit % N))
  else .constant false

/-- Evaluate each matrix entry on the integer grid and compute one determinant per sample point. -/
abbrev polynomialMatrixDeterminantGrid (q n : ℕ) : LayerSchedule :=
  (polynomialMatrixGrid q).routeInto ((berkowitzDeterminantSchedule q n).replicate (2 ^ q))
    (polynomialMatrixDeterminantRoute q n)

private theorem polynomialMatrixDeterminantGrid_pack {q n : ℕ} (hq : 0 < q)
    (A : PolynomialMatrixWord q)
    (hp : ∀ i j, (A i j).natDegree < 2 ^ q) :
    (fun wire : Fin ((berkowitzDeterminantSchedule q n).replicate (2 ^ q)).literalCount =>
      (polynomialMatrixDeterminantRoute q n wire.val).eval ((polynomialMatrixGrid q).contents
        (polynomialMatrixGridInputs A) (polynomialMatrixGrid q).depth)) =
      (berkowitzDeterminantSchedule q n).packBlocks (fun sample : Fin (2 ^ q) =>
        matrixWordBits (A.map (fun p => p.eval (sample.val : Word q)))) := by
  funext wire
  let D := berkowitzDeterminantSchedule q n
  obtain ⟨sample, digit, hw⟩ := exists_block_address wire
  simp only [polynomialMatrixDeterminantRoute, LayerSchedule.packBlocks, hw,
    block_address_div sample digit, block_address_mod sample digit]
  have hlit : D.literalCount = (2 ^ q * 2 ^ q) * 2 ^ q := rfl
  by_cases hd : digit.val < (2 ^ q * 2 ^ q) * 2 ^ q
  · have hD : digit.val < D.literalCount := hlit ▸ hd
    rw [ite_eq_left hd, dite_eq_left hD, AddressedGate.eval]
    let addr : Fin ((2 ^ q * 2 ^ q) * 2 ^ q) := ⟨digit.val, hd⟩
    obtain ⟨cell, bit, ha⟩ := exists_block_address addr
    obtain ⟨i, j, hc⟩ := exists_block_address cell
    have he : cell = matrixCell i j := Fin.ext hc
    have hx : addr = matrixTerm i j bit := Fin.ext (ha.trans (by rw [he]; rfl))
    change _ = matrixWordBits _ addr
    rw [hx, matrixWordBits_term]
    rw [show digit.val = (matrixTerm i j bit).val from congrArg Fin.val hx]
    rw [show (matrixTerm i j bit).val / 2 ^ q = (matrixCell i j).val from
      block_address_div (matrixCell i j) bit, show (matrixTerm i j bit).val % 2 ^ q = bit.val from
      block_address_mod (matrixCell i j) bit]
    exact polynomialMatrixGrid_read hq A hp sample i j bit
  · have hD : ¬ digit.val < D.literalCount := hlit ▸ hd
    rw [ite_eq_right hd, dite_eq_right hD, AddressedGate.eval]

/-- Each slot is the determinant of its own sample matrix modulo the word base. -/
theorem polynomialMatrixDeterminantGrid_read {q n : ℕ} (hq : 0 < q) (hn : n + 1 ≤ 2 ^ q)
    (A : PolynomialMatrixWord q) (hp : ∀ i j, (A i j).natDegree < 2 ^ q)
    (sample bit : Fin (2 ^ q)) :
    (polynomialMatrixDeterminantGrid q n).contents (polynomialMatrixGridInputs A)
      (polynomialMatrixDeterminantGrid q n).depth
      (sample.val * (berkowitzDeterminantSchedule q n).width + bit.val) =
    modularBit (restrictMatrixWord (A.map (fun p => p.eval (sample.val : Word q)))
      ((Nat.le_succ n).trans hn)).det bit := by
  let D := berkowitzDeterminantSchedule q n
  have hD : 2 ^ q ≤ D.resultCount := by
    change 2 ^ q ≤ (if Even n then bitSource (2 ^ q) else wordSubtractSchedule q).resultCount
    split <;> rfl
  let pos : Fin D.width := bit.castLE (hD.trans D.resultCount_le)
  rw [LayerSchedule.routeInto_contents, polynomialMatrixDeterminantGrid_pack hq A hp]
  let args (j : Fin (2 ^ q)) : Fin D.literalCount → Bool :=
    matrixWordBits (A.map (fun p => p.eval (j.val : Word q)))
  change (D.replicate (2 ^ q)).contents (D.packBlocks args) D.depth
    (sample.val * D.width + pos.val) = _
  exact (D.replicate_contents args D.depth sample pos).trans
    (berkowitzDeterminantSchedule_contents _ hn bit)

/-- Transposition is computed from the two short indices of a sample and entry. -/
theorem polynomialMatrixDeterminantGridDirectory {q n : List Bool → ℕ}
    (hq : Complexity.UnaryFn q) (hn : DirectoryNat n) :
    LayerDirectory (fun x => polynomialMatrixDeterminantGrid (q x) (n x)) := by
  let N := DirectoryNat.twoPow hq
  let G := integerPolynomialGridDirectory hq
  let D := berkowitzDeterminantDirectory hq hn
  let E := polynomialEvalDirectory hq
  apply (G.replicate (N.mul N)).routeInto (D.replicate N)
  intro shape layer wire hs _ hw
  let width := D.width.comp hs
  let num := N.comp hs
  let bit := hw.mod width
  let sample := hw.div width
  exact .branch (bit.lt ((num.mul num).mul num))
    (.copy ((((bit.div num).mul (G.width.comp hs)).add
      ((sample.mul (E.width.comp hs)).add (bit.mod num))))) (DirectoryGate.constant false)

end RelativizedClasses
