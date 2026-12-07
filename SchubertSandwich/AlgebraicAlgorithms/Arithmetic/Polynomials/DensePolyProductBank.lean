import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ConvolutionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.WordRounds
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductBank
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.BankDirectory

/-! # Balanced products of dense polynomial coefficient prefixes -/

namespace RelativizedClasses

open Complexity Polynomial
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Repeat the checked convolution in a balanced tree of coefficient banks. -/
abbrev densePolynomialProductBank (q t : ℕ) : LayerSchedule :=
  let S := convolutionSeparated q
  balancedBitTail (2 ^ q * 2 ^ q) t S (bitSource (2 ^ t * S.width)) rfl rfl

/-- Pack each input polynomial's coefficient prefix into its multiplication block and initialize the
second operand to zero. -/
noncomputable def densePolynomialProductBankInputs {q t : ℕ} (p : ℕ → (Word q)[X]) :
    Fin (densePolynomialProductBank q t).literalCount → Bool :=
  (convolutionSeparated q).packBlocks (fun i : Fin (2 ^ t) =>
    carryInputs (polynomialPrefixBits (p i.val)) (polynomialPrefixBits 0))

private theorem densePolynomialProductBank_round {q t r : ℕ} (hr : r ≤ t)
    (p : ℕ → (Word q)[X]) (b : Fin (2 ^ t)) (i : Fin (2 ^ q * 2 ^ q)) :
    let S := convolutionSeparated q
    (densePolynomialProductBank q t).contents (densePolynomialProductBankInputs p)
      (r * (S.depth + 1)) (b.val * S.width + i.val) =
      polynomialPrefixBits (wordMultiplicationLevel p r b) i := by
  intro S
  induction r generalizing b i with
  | zero =>
    rw [Nat.zero_mul]
    let args (b : Fin (2 ^ t)) : Fin S.literalCount → Bool :=
      carryInputs (polynomialPrefixBits (p b.val)) (polynomialPrefixBits 0)
    let j : Fin S.width := i.castLE S.resultCount_le
    change (S.replicate (2 ^ t)).contents (S.packBlocks args) 0 (b.val * S.width + j.val) = _
    refine (S.replicate_contents args 0 b j).trans ?_
    have hi : i.val < S.literalCount := i.isLt.trans_le (Nat.le_mul_of_pos_left _ (by decide))
    change S.contents (args b) 0 i.val = polynomialPrefixBits (p b.val) i
    simp only [LayerSchedule.contents, dite_eq_left hi, args, carryInputs, dite_eq_left i.isLt]
  | succ r ih =>
    have hbits : 0 < 2 ^ q * 2 ^ q := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    have h := balancedBitTail_round (Nat.lt_of_succ_le hr) hbits S (bitSource (2 ^ t * S.width))
      (show S.literalCount = 2 * (2 ^ q * 2 ^ q) from rfl)
      (show S.resultCount = 2 ^ q * 2 ^ q from rfl) rfl
      (densePolynomialProductBankInputs (q := q) (t := t) p)
      polynomialPrefixBits (· * ·) (fun x y i => convolutionSeparated_eval x y i)
      (wordMultiplicationLevel p r) (fun b i => by
        simp only [Nat.zero_add]
        exact ih (Nat.le_of_succ_le hr) b i) b i
    change (densePolynomialProductBank q t).contents _ (0 + (r + 1) * (S.depth + 1)) _ = _ at h
    rw [Nat.zero_add] at h
    exact h

/-- Each dense output coefficient agrees with the product of the entire input bank. -/
theorem densePolynomialProductBank_eval {q t : ℕ} (p : ℕ → (Word q)[X]) (i : Fin (2 ^ q * 2 ^ q)) :
    (densePolynomialProductBank q t).circuit.eval (densePolynomialProductBankInputs p) i =
      polynomialPrefixBits (∏ j ∈ Finset.range (2 ^ t), p j) i := by
  rw [LayerSchedule.eval_eq_contents]
  have h := densePolynomialProductBank_round (q := q) (r := t) le_rfl p (0 : Fin (2 ^ t)) i
  dsimp only at h
  rw [wordMultiplicationLevel_eq_prod p t _ (by simp)] at h
  simpa only [Fin.val_zero, zero_mul, zero_add] using h

/-- The convolution tree has a directory computable from the two unary address lengths. -/
theorem densePolynomialProductBankDirectory {q t : List Bool → ℕ} (hq : UnaryFn q)
    (ht : UnaryFn t) :
    LayerDirectory (fun x => densePolynomialProductBank (q x) (t x)) := by
  let N := DirectoryNat.twoPow hq
  exact (convolutionSeparatedDirectory hq).encodedProductBank (N.mul N) ht (fun _ => rfl)

end RelativizedClasses
