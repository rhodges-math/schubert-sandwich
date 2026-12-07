import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.DensePolynomialLinearOps
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.WordRounds
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.BankDirectory

/-! # Parallel sums of dense polynomial prefixes -/

namespace RelativizedClasses

open Complexity Polynomial
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem densePolynomialAdd_prefix {q : ℕ} (p r : (Word q)[X])
    (i : Fin (2 ^ q * 2 ^ q)) :
    (densePolynomialLinearOp q false).circuit.eval
      (carryInputs (polynomialPrefixBits p) (polynomialPrefixBits r)) i =
      polynomialPrefixBits (p + r) i := by
  obtain ⟨j, bit, h⟩ := exists_block_address i
  rw [show i = polynomialPrefixAddress j bit from Fin.ext h, polynomialPrefixBits_at]
  exact densePolynomialLinearOp_eval false p r j bit

/-- The bit-prefix adder is repeated over pairs at each level of a sum tree. -/
abbrev densePolynomialSumBank (q t : ℕ) : LayerSchedule :=
  let S := densePolynomialLinearOp q false
  balancedBitTail (2 ^ q * 2 ^ q) t S (bitSource (2 ^ t * S.width)) rfl rfl

/-- Initialize each block of the sum tree with its input polynomial prefix and a zero second
operand. -/
noncomputable def densePolynomialSumBankInputs {q t : ℕ} (p : ℕ → (Word q)[X]) :
    Fin (densePolynomialSumBank q t).literalCount → Bool :=
  (densePolynomialLinearOp q false).packBlocks (fun i : Fin (2 ^ t) =>
    carryInputs (polynomialPrefixBits (p i.val)) (polynomialPrefixBits 0))

private theorem densePolynomialSumBank_round {q t r : ℕ} (hr : r ≤ t)
    (p : ℕ → (Word q)[X]) (b : Fin (2 ^ t)) (i : Fin (2 ^ q * 2 ^ q)) :
    let S := densePolynomialLinearOp q false
    (densePolynomialSumBank q t).contents (densePolynomialSumBankInputs p)
      (r * (S.depth + 1)) (b.val * S.width + i.val) =
      polynomialPrefixBits (wordSumLevel p r b) i := by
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
      (densePolynomialSumBankInputs (q := q) (t := t) p)
      polynomialPrefixBits (· + ·) densePolynomialAdd_prefix
      (wordSumLevel p r) (fun b i => by
        simp only [Nat.zero_add]
        exact ih (Nat.le_of_succ_le hr) b i) b i
    change (densePolynomialSumBank q t).contents _ (0 + (r + 1) * (S.depth + 1)) _ = _ at h
    rw [Nat.zero_add] at h
    exact h

/-- The output prefix gives the exact modular sum coefficient by coefficient. -/
theorem densePolynomialSumBank_eval {q t : ℕ} (p : ℕ → (Word q)[X]) (i : Fin (2 ^ q * 2 ^ q)) :
    (densePolynomialSumBank q t).circuit.eval (densePolynomialSumBankInputs p) i =
      polynomialPrefixBits (∑ j ∈ Finset.range (2 ^ t), p j) i := by
  rw [LayerSchedule.eval_eq_contents]
  have h := densePolynomialSumBank_round (q := q) (r := t) le_rfl p (0 : Fin (2 ^ t)) i
  dsimp only at h
  rw [wordSumLevel_eq_sum p t _ (by simp)] at h
  simpa only [Fin.val_zero, zero_mul, zero_add] using h

/-- A single compact directory describes all levels of the sum. -/
theorem densePolynomialSumBankDirectory {q t : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) :
    LayerDirectory (fun x => densePolynomialSumBank (q x) (t x)) := by
  let N := DirectoryNat.twoPow hq
  exact (densePolynomialLinearOpDirectory hq false).encodedProductBank (N.mul N) ht (fun _ => rfl)

end RelativizedClasses
