import SchubertSandwich.Paper.ParameterBounds
import SchubertSandwich.Encodings.NaturalBits
import SchubertSandwich.LinearProgramming.Words.Mul
import SchubertSandwich.LinearProgramming.Vectors.Loop

/-!
# Polynomial-time concrete precisions, lengths and scalar words

Polynomial natural size parameters are computed in unary. Exponentially large dyadic
denominators and cleared scalar numerators are computed directly in binary working words.
-/

namespace Sandwich

open Complexity LinearProgramming Encodings

/-- The common source and target dimension is polynomial-time in unary. -/
theorem coordinateDimension_unary {N : List Bool → ℕ} (hN : UnaryFn N) :
    UnaryFn fun z => coordinateDimension (N z) := (UnaryFn.const 2).mul (hN.mul hN)

/-- The prescribed derivative cap is polynomial-time in unary. -/
theorem coverBound_unary {N : List Bool → ℕ} (hN : UnaryFn N) :
    UnaryFn fun z => coverBound (N z) := by
  have hd₂ := (coordinateDimension_unary hN).mul (coordinateDimension_unary hN)
  exact ((UnaryFn.const (10 ^ 6)).mul (hd₂.mul (coordinateDimension_unary hN))).of_eq fun z => by
    unfold coverBound
    ring

/-- The large integer coefficient cap is computed as a binary word. -/
theorem coefficientCap_wordFn {N W : List Bool → ℕ} (hN : UnaryFn N) (hW : UnaryFn W) :
    WordFn W fun z => (coefficientCap (N z) : ℤ) := by
  have hd := coordinateDimension_unary hN
  simpa only [coefficientCap, Nat.cast_pow] using (WordFn.ofNat hW hd).pow hd

private theorem clog_unary_of_pred_word {N W : List Bool → ℕ}
    (hword : WordFn W fun z => ((N z - 1 : ℕ) : ℤ))
    (hfit : ∀ z, N z - 1 < 2 ^ W z) : UnaryFn fun z => Nat.clog 2 (N z) := by
  apply (binSize_unary hword.mem_FP).of_eq
  intro z
  rw [binValLE_word, residue_natCast, Nat.mod_eq_of_lt (hfit z), clog_two_eq_size_pred]

private theorem unary_max {A B : List Bool → ℕ} (hA : UnaryFn A) (hB : UnaryFn B) :
    UnaryFn fun z => max (A z) (B z) := by
  exact (UnaryFn.ite (FPPred.le hA hB) hB hA).of_eq fun z => by
    split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (le_of_not_ge h)).symm

/-- The reserved coefficient-cap slot width is polynomial-time in unary. -/
theorem slotBits_unary {N : List Bool → ℕ} (hN : UnaryFn N) :
    UnaryFn fun z => slotBits (N z) := by
  have hd := coordinateDimension_unary hN
  have hW : UnaryFn fun z => 2 * coordinateDimension (N z) ^ 2 + 1 := by
    simpa only [pow_two] using ((UnaryFn.const 2).mul (hd.mul hd)).add (UnaryFn.const 1)
  apply clog_unary_of_pred_word ((coefficientCap_wordFn hN hW).sub (WordFn.const hW 1) |>.of_eq ?_)
  · intro z
    exact (Nat.sub_le _ _).trans_lt ((coefficientCap_le_two_pow_budget (N z)).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  · intro z
    rw [Nat.cast_sub (one_le_coefficientCap (N z)), Nat.cast_one]

/-- The three fixed-width permutation fields have a polynomial-time unary length. -/
theorem permutationFieldBits_unary {N : List Bool → ℕ} (hN : UnaryFn N) :
    UnaryFn fun z => permutationFieldBits (N z) :=
  ((UnaryFn.const 3).mul hN).mul (natClogTwo_unary (hN.add (UnaryFn.const 1)))

/-- The logarithmic offset guard is computed in polynomial time. -/
theorem compressionOverhead_unary {N : List Bool → ℕ} (hN : UnaryFn N) :
    UnaryFn fun z => compressionOverhead (N z) := by
  have hd := coordinateDimension_unary hN
  have hk := (coverBound_unary hN).add (UnaryFn.const 1)
  have hfactor : UnaryFn fun z => slabWidthFactor (N z) := by
    simpa only [slabWidthFactor, pow_two] using
      ((UnaryFn.const 8).mul hd).mul (hk.mul hk)
  exact natClogTwo_unary ((UnaryFn.const 2).mul hfactor)

/-- All fixed description fields have a polynomial-time unary total. -/
theorem descriptionOverhead_unary {N : List Bool → ℕ} (hN : UnaryFn N) :
    UnaryFn fun z => descriptionOverhead (N z) :=
  ((((permutationFieldBits_unary hN).add (slotBits_unary hN)).add
    (natClogTwo_unary (coordinateDimension_unary hN))).add (UnaryFn.const 1)).add
      ((coordinateDimension_unary hN).mul (compressionOverhead_unary hN))

/-- The least exponent meeting the three mesh tests is computed in unary. -/
theorem meshBasePrecision_unary {N : List Bool → ℕ} (hN : UnaryFn N) :
    UnaryFn fun z => meshBasePrecision (N z) :=
  unary_max (UnaryFn.const 5) (unary_max
    (natClogTwo_unary ((UnaryFn.const 100).mul hN))
    (natClogTwo_unary (((UnaryFn.const 1000).mul (coordinateDimension_unary hN)).mul
      ((coverBound_unary hN).add (UnaryFn.const 1)))))

/-- The least admissible source exponent is polynomial-time in unary. -/
theorem sourcePrecision_unary {N S : List Bool → ℕ} (hN : UnaryFn N) (hS : UnaryFn S) :
    UnaryFn fun z => sourcePrecision (N z) (S z) :=
  unary_max (meshBasePrecision_unary hN) ((UnaryFn.const 2).mul
    ((hS.add (descriptionOverhead_unary hN)).add
      ((coordinateDimension_unary hN).mul
        ((natClogTwo_unary ((UnaryFn.const 100).mul hN)).sub (UnaryFn.const 1)))))

/-- The target mesh precision is polynomial-time in unary. -/
theorem targetPrecision_unary {N S : List Bool → ℕ} (hN : UnaryFn N) (hS : UnaryFn S) :
    UnaryFn fun z => targetPrecision (N z) (S z) :=
  (UnaryFn.const 3).mul (sourcePrecision_unary hN hS)

/-- The component-evaluation guard precision is polynomial-time in unary. -/
theorem evaluationPrecision_unary {N S : List Bool → ℕ} (hN : UnaryFn N) (hS : UnaryFn S) :
    UnaryFn fun z => evaluationPrecision (N z) (S z) :=
  ((targetPrecision_unary hN hS).add (coordinateDimension_unary hN)).add (UnaryFn.const 4)

/-- The exact prescribed seed length is polynomial-time, including its ceiling logarithm. -/
theorem seedLength_unary {N S : List Bool → ℕ} (hN : UnaryFn N) (hS : UnaryFn S) :
    UnaryFn fun z => seedLength (N z) (S z) :=
  (coordinateDimension_unary hN).mul ((targetPrecision_unary hN hS).sub
    ((natClogTwo_unary ((UnaryFn.const 100).mul hN)).sub (UnaryFn.const 1)))

/-- The exact common witness length is polynomial-time in unary. -/
theorem witnessLength_unary {N S : List Bool → ℕ} (hN : UnaryFn N) (hS : UnaryFn S) :
    UnaryFn fun z => witnessLength (N z) (S z) :=
  ((coordinateDimension_unary hN).mul (sourcePrecision_unary hN hS)).add (slotBits_unary hN)

private theorem natTwoPow_wordFn {A W : List Bool → ℕ} (hA : UnaryFn A) (hW : UnaryFn W) :
    WordFn W fun z => ((2 ^ A z : ℕ) : ℤ) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat, one_mul] using (WordFn.const hW 1).mul_pow hA

/-- The exact common predicate denominator is polynomial-time in binary. -/
theorem predicateDenominator_wordFn {N S W : List Bool → ℕ}
    (hN : UnaryFn N) (hS : UnaryFn S) (hW : UnaryFn W) :
    WordFn W fun z => (predicateDenominator (N z) (S z) : ℤ) :=
  natTwoPow_wordFn (((targetPrecision_unary hN hS).add
    (sourcePrecision_unary hN hS)).add (UnaryFn.const 3)) hW

/-- The exact half-mesh radius numerator is polynomial-time in binary. -/
theorem predicateRadiusNum_wordFn {N S W : List Bool → ℕ}
    (hN : UnaryFn N) (hS : UnaryFn S) (hW : UnaryFn W) :
    WordFn W fun z => (predicateRadiusNum (N z) (S z) : ℤ) :=
  natTwoPow_wordFn ((targetPrecision_unary hN hS).add (UnaryFn.const 2)) hW

/-- The exact retained affine-error numerator is polynomial-time in binary. -/
theorem predicateErrorNum_wordFn {N S W : List Bool → ℕ}
    (hN : UnaryFn N) (hS : UnaryFn S) (hW : UnaryFn W) :
    WordFn W fun z => (predicateErrorNum (N z) (S z) : ℤ) := by
  have hlast := (WordFn.ofNat hW (coverBound_unary hN)).mul_pow
    (((targetPrecision_unary hN hS).sub (sourcePrecision_unary hN hS)).add (UnaryFn.const 1))
  simpa only [predicateErrorNum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    hlast

/-- The exact full-mesh Good numerator is polynomial-time in binary. -/
theorem predicateGoodNum_wordFn {N S W : List Bool → ℕ}
    (hN : UnaryFn N) (hS : UnaryFn S) (hW : UnaryFn W) :
    WordFn W fun z => (predicateGoodNum (N z) (S z) : ℤ) := by
  have hfirst := natTwoPow_wordFn ((sourcePrecision_unary hN hS).add (UnaryFn.const 3)) hW
  have hlast := (WordFn.ofNat hW (coverBound_unary hN)).mul_pow
    ((targetPrecision_unary hN hS).add (UnaryFn.const 3))
  simpa only [predicateGoodNum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    hfirst.add hlast

end Sandwich
