import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.WordRounds
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Sum
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleRouting

/-! # Fixed-width parallel products of a whole bank of words -/

namespace RelativizedClasses

open scoped BigOperators

/-- Reduce adjacent pairs of words by multiplication. -/
abbrev wordMultiplicationLevel {n : ℕ} {M : Type*} [Mul M] (values : ℕ → M)
    (level : ℕ) (block : Fin n) : M :=
  Additive.toMul (wordSumLevel (fun i => Additive.ofMul (values i)) level block)

private theorem wordMultiplicationLevel_succ {n : ℕ} {M : Type*} [Mul M] (values : ℕ → M)
    (level : ℕ) (block : Fin n) :
    wordMultiplicationLevel values (level + 1) block =
      wordMultiplicationLevel values level (productLeftBlock block) *
        wordMultiplicationLevel values level (productRightBlock block) := by
  rfl

/-- Every full block contains exactly the product of its original words. -/
theorem wordMultiplicationLevel_eq_prod {n : ℕ} {M : Type*} [CommMonoid M] (values : ℕ → M)
    (level : ℕ) (block : Fin n) (hblock : (block.val + 1) * 2 ^ level ≤ n) :
    wordMultiplicationLevel values level block =
      ∏ j ∈ Finset.range (2 ^ level), values (block.val * 2 ^ level + j) := by
  unfold wordMultiplicationLevel
  rw [wordSumLevel_eq_sum _ _ _ hblock]
  rfl

/-- Run one modular multiplication per block in each reduction round. -/
abbrev wordProductBank (q t : ℕ) : LayerSchedule :=
  let P := productSchedule q
  balancedWordTail q t P (bitSource (2 ^ t * P.width)) rfl rfl

/-- Only the low word of each initial block contains the input. -/
def wordProductBankInputs {q t : ℕ} (values : ℕ → ZMod (2 ^ (2 ^ q))) :
    Fin (wordProductBank q t).literalCount → Bool :=
  (productSchedule q).packBlocks fun b : Fin (2 ^ t) =>
    binaryWordInputs rfl (values b.val) 0

private theorem wordProductBank_boundary {q t r : ℕ} (hr : r ≤ t)
    (values : ℕ → ZMod (2 ^ (2 ^ q))) (b : Fin (2 ^ t)) (i : Fin (2 ^ q)) :
    (wordProductBank q t).contents (wordProductBankInputs values) (r * ((productSchedule
      q).depth + 1))
      (b.val * (productSchedule q).width + i.val) =
        modularBit (wordMultiplicationLevel values r b) i := by
  let P := productSchedule q
  let seed := bitSource (2 ^ t * P.width)
  induction r generalizing b i with
  | zero =>
    rw [Nat.zero_mul]
    let args := fun b : Fin (2 ^ t) => binaryWordInputs (s := P) rfl (values b.val) 0
    let j : Fin P.width := ⟨i.val, i.isLt.trans_le P.resultCount_le⟩
    change (P.replicate (2 ^ t)).contents (P.packBlocks args) 0 (b.val * P.width + j.val) = _
    rw [P.replicate_contents args 0 b j]
    change P.contents (args b) 0 i.val = modularBit (values b.val) i
    have hi : i.val < P.literalCount := by
      change i.val < 2 * 2 ^ q
      have h := i.isLt
      omega
    simp only [LayerSchedule.contents, dite_eq_left hi, args, binaryWordInputs, carryInputs,
      Fin.val_cast, dite_eq_left i.isLt]
  | succ r ih =>
    have h := balancedWordTail_round (Nat.lt_of_succ_le hr) P seed rfl rfl rfl
      (wordProductBankInputs (q := q) (t := t) values)
      (· * ·) (fun x y j => productSchedule_eval x y j) (wordMultiplicationLevel values r)
      (fun b j => by
        change (wordProductBank q t).contents (wordProductBankInputs values)
          (0 + r * (P.depth + 1)) (b.val * P.width + j.val) = _
        rw [Nat.zero_add]
        exact ih (Nat.le_of_succ_le hr) b j) b i
    rw [wordMultiplicationLevel_succ]
    change (balancedWordTail q t P seed rfl rfl).contents (wordProductBankInputs values)
      ((r + 1) * (P.depth + 1)) (b.val * P.width + i.val) = _
    simpa only [show seed.depth = 0 from rfl, Nat.zero_add] using h

/-- The low output word is the product modulo the fixed word base. -/
theorem wordProductBank_eval {q t : ℕ} (values : ℕ → ZMod (2 ^ (2 ^ q))) (i : Fin (2 ^ q)) :
    (wordProductBank q t).circuit.eval (wordProductBankInputs values) i =
      modularBit (∏ j ∈ Finset.range (2 ^ t), values j) i := by
  rw [LayerSchedule.eval_eq_contents]
  have h := wordProductBank_boundary (q := q) (r := t) le_rfl values (0 : Fin (2 ^ t)) i
  rw [wordMultiplicationLevel_eq_prod values t _ (by simp)] at h
  simpa only [Fin.val_zero, zero_mul, zero_add] using h

/-- Each tree level uses one routing layer and one multiplication schedule. -/
theorem wordProductBank_depth (q t : ℕ) :
    (wordProductBank q t).depth = t * (2 + q * (2 * q + 9)) := by
  change 0 + t * ((productSchedule q).depth + 1) = _
  rw [productSchedule_depth, zero_add]
  congr 1
  omega

/-- The allocated register bank has polynomial width in the number and size of words. -/
theorem wordProductBank_width_le (q t : ℕ) : (wordProductBank q t).width ≤ 2 ^ (t + 3 * q + 4) := by
  change 2 ^ t * (productSchedule q).width ≤ _
  have h := Nat.mul_le_mul_left (2 ^ t) (productSchedule_width_le q)
  rw [← Nat.pow_add] at h
  simpa only [Nat.add_assoc] using h

end RelativizedClasses
