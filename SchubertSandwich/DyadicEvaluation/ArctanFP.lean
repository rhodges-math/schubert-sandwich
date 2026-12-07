import SchubertSandwich.DyadicEvaluation.ArctanIntegers
import SchubertSandwich.LinearProgramming.Vectors.Loop

/-!
# Polynomial-time integer arctangent data

Quadratic fixed-width words hold the integer data of the rational arctangent sums. Bounded
product loops compute their factorials and powers with a polynomial-time unary truncation length.
-/

namespace DyadicEvaluation

open Complexity LinearProgramming

/-- A quadratic word width for integer arctangent numerator and denominator computations. -/
def arctanWidth (m : ℕ) : ℕ := 64 * (m + 1) ^ 2 + 2

/-- The arctangent word width is polynomial-time in a unary truncation length. -/
theorem arctanWidth_unary {M : List Bool → ℕ} (hM : UnaryFn M) :
    UnaryFn fun z => arctanWidth (M z) := by
  have hs := hM.add (UnaryFn.const 1)
  exact (((UnaryFn.const 64).mul (hs.mul hs)).add (UnaryFn.const 2)).of_eq
    fun z => by rw [arctanWidth, pow_two]

/-- Increasing the unary size parameter increases the common signed-word width. -/
theorem arctanWidth_mono {m n : ℕ} (hmn : m ≤ n) : arctanWidth m ≤ arctanWidth n := by
  unfold arctanWidth
  have h := Nat.pow_le_pow_left (Nat.add_le_add_right hmn 1) 2
  omega

/-- A value bounded by the arctangent binary budget fits in the chosen signed word. -/
theorem fits_arctanWidth {m : ℕ} {v : ℤ}
    (hv : |v| ≤ (2 : ℤ) ^ (64 * (m + 1) ^ 2)) : Fits (arctanWidth m) v := by
  change |v| < (2 : ℤ) ^ ((64 * (m + 1) ^ 2 + 2) - 1)
  have hexp : 64 * (m + 1) ^ 2 + 2 - 1 = 64 * (m + 1) ^ 2 + 1 := by omega
  rw [hexp, pow_succ]
  have hpositive : (0 : ℤ) < 2 ^ (64 * (m + 1) ^ 2) := by positivity
  linarith


/-- The arctangent common denominator is computable in polynomial time as a fixed-width word. -/
theorem arctanDenominator_wordFn {M T W : List Bool → ℕ} (hM : UnaryFn M)
    (hW : UnaryFn W) (hT : WordFn W fun z => (T z : ℤ)) :
    WordFn W fun z => (arctanDenominator (T z) (M z) : ℤ) := by
  have hexp : UnaryFn fun z => 2 * M z + 1 :=
    ((UnaryFn.const 2).mul hM).add (UnaryFn.const 1)
  have hfac := WordFn.factorial hW hexp
  have hpow := hT.pow hexp
  exact (hfac.mul hpow).of_eq fun z => by
    simp only [arctanDenominator, Nat.cast_mul, Nat.cast_pow]

/-- Factorials through the common series degree fit in the arctangent signed word. -/
theorem arctan_factorial_fits (m : ℕ) {k : ℕ} (hk : k ≤ 2 * m + 1) :
    Fits (arctanWidth m) (k.factorial : ℤ) := by
  apply fits_arctanWidth
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) k.factorial)]
  have hfac : ((2 * m + 1).factorial : ℤ) ≤
      (2 : ℤ) ^ ((2 * m + 1) * (2 * m + 1)) := by
    exact_mod_cast factorial_le_two_pow_sq (2 * m + 1)
  have hle : (k.factorial : ℤ) ≤ ((2 * m + 1).factorial : ℤ) := by
    exact_mod_cast Nat.factorial_le hk
  exact hle.trans (hfac.trans (pow_le_pow_right₀ (by norm_num) (by nlinarith)))

/-- Every odd divisor used in an arctangent numerator fits in the common signed word. -/
theorem arctan_odd_fits {m i : ℕ} (hi : i ≤ m) :
    Fits (arctanWidth m) ((2 * i + 1 : ℕ) : ℤ) := by
  apply fits_arctanWidth
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (2 * i + 1))]
  have hodd : 2 * i + 1 ≤ 2 ^ (2 * i + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  exact_mod_cast hodd.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))

/-- Restricting a unary loop index to its input-dependent bound preserves polynomial time. -/
theorem min_index_unary {M : List Bool → ℕ} (hM : UnaryFn M) :
    UnaryFn fun y => min (pairSnd y).length (M (pairFst y)) := by
  have hctx := hM.comp pairFst_mem_FP
  exact (UnaryFn.ite (FPPred.lt UnaryFn.index hctx) UnaryFn.index hctx).of_eq
    fun y => by split_ifs <;> omega

/-- The common arctangent numerator is computable in polynomial time as a fixed-width word. -/
theorem arctanNumerator_wordFn {M W : List Bool → ℕ} (hM : UnaryFn M)
    (hW : UnaryFn W) (hwidth : ∀ z, arctanWidth (M z) ≤ W z) (c : ℕ) :
    WordFn W fun z => arctanNumerator c (M z) := by
  have hctx := hM.comp pairFst_mem_FP
  have hWctx := hW.comp pairFst_mem_FP
  have hindex := min_index_unary hM
  have hexp : UnaryFn fun y => 2 * M (pairFst y) + 1 :=
    ((UnaryFn.const 2).mul hctx).add (UnaryFn.const 1)
  have hodd : UnaryFn fun y => 2 * min (pairSnd y).length (M (pairFst y)) + 1 :=
    ((UnaryFn.const 2).mul hindex).add (UnaryFn.const 1)
  have hfac := WordFn.factorial hWctx hexp
  have hdivisor := WordFn.ofNat hWctx hodd
  have hquot := hfac.div_of_dvd hdivisor
    (fun y => (arctan_factorial_fits (M (pairFst y)) le_rfl).mono (hwidth (pairFst y)))
    (fun y => (arctan_odd_fits (Nat.min_le_right _ _)).mono (hwidth (pairFst y)))
    (fun y => by positivity)
    (fun y => by
      exact_mod_cast Nat.dvd_factorial (by omega : 0 <
        2 * min (pairSnd y).length (M (pairFst y)) + 1) (by omega))
  have hsign := (WordFn.const hWctx (-1)).pow hindex
  have hpowers := (WordFn.const hWctx (c : ℤ)).pow
    ((UnaryFn.const 2).mul (hctx.sub hindex))
  have hterm := (hsign.mul hquot).mul hpowers
  have hsum := WordFn.sum hW hM
    (f := fun z i => (-1 : ℤ) ^ min i (M z) *
      (((2 * M z + 1).factorial : ℤ) / ((2 * min i (M z) + 1 : ℕ) : ℤ)) *
        (c : ℤ) ^ (2 * (M z - min i (M z)))) hterm
  exact hsum.of_eq fun z => by
    apply Finset.sum_congr rfl
    intro i hi
    have hmin : min i (M z) = i := Nat.min_eq_left (Nat.le_of_lt (Finset.mem_range.mp hi))
    simp only [hmin, Int.natCast_div]

end DyadicEvaluation
