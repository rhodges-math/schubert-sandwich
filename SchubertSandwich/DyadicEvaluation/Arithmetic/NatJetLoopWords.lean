import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetBounds
import SchubertSandwich.DyadicEvaluation.Arithmetic.DyadicTruncationFP

/-!
# Uniform dyadic outputs for rational matrix derivative products

The integer loop supplies a selected numerator, and a scalar product loop supplies its common
denominator. A polynomial bit budget and final signed dyadic truncation give the word output.
-/

namespace DyadicEvaluation

open Complexity LinearProgramming Encodings

/-- A common bit budget for product numerators and denominators, including the empty product. -/
def natJetLoopBitBudget (B n K : ℕ) : ℕ := (B + n + 2) * (K + 1)

/-- The signed-word width used throughout a product and its final dyadic truncation. -/
def natJetLoopWidth (a B n K : ℕ) : ℕ := dyadicWidth a (natJetLoopBitBudget B n K)

/-- The common rational product bit budget is polynomial-time in unary. -/
theorem natJetLoopBitBudget_unary {B N K : List Bool → ℕ}
    (hB : UnaryFn B) (hN : UnaryFn N) (hK : UnaryFn K) :
    UnaryFn fun z => natJetLoopBitBudget (B z) (N z) (K z) :=
  ((hB.add hN).add (UnaryFn.const 2)).mul (hK.add (UnaryFn.const 1))

/-- The final product and rounding word width is polynomial-time in unary. -/
theorem natJetLoopWidth_unary {A B N K : List Bool → ℕ}
    (hA : UnaryFn A) (hB : UnaryFn B) (hN : UnaryFn N) (hK : UnaryFn K) :
    UnaryFn fun z => natJetLoopWidth (A z) (B z) (N z) (K z) :=
  dyadicWidth_unary hA (natJetLoopBitBudget_unary hB hN hK)

/-- Every selected product numerator has the common polynomial binary-length bound. -/
theorem natJetLoopEntry_abs_le (n d B K : ℕ) (factors : ℕ → NatMatrixJet ℤ)
    (hf : ∀ i < K, NatMatrixJetAbsBound n d (factors i) ((2 : ℤ) ^ B))
    {q : ℕ} (hq : q < natJetStateLength n d) :
    |natJetEntry n d (natMatrixJetLoop n factors K) q| ≤
      (2 : ℤ) ^ natJetLoopBitBudget B n K := by
  have h := natJetEntry_abs_bound (natMatrixJetLoop_abs_bound n d B K factors hf) hq
  exact h.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ K)))

/-- The denominator product satisfies the same common polynomial binary-length bound. -/
theorem natJetLoopDenominator_abs_le (n B K : ℕ) (denominator : ℕ → ℤ)
    (hd : ∀ i < K, |denominator i| ≤ (2 : ℤ) ^ B) :
    |∏ i ∈ Finset.range K, denominator i| ≤ (2 : ℤ) ^ natJetLoopBitBudget B n K := by
  refine (denominatorProduct_abs_le hd).trans (pow_le_pow_right₀ (by norm_num) ?_)
  exact Nat.mul_le_mul (by omega : B ≤ B + n + 2) (Nat.le_succ K)

/-- A selected entry of the exact uniform integer product loop is a polynomial-time signed word. -/
theorem natJetLoopEntry_wordFn {W N D K Q : List Bool → ℕ}
    {factor : List Bool → ℕ → List Bool} {factors : List Bool → ℕ → NatMatrixJet ℤ}
    (hW : UnaryFn W) (hN : UnaryFn N) (hD : UnaryFn D) (hK : UnaryFn K) (hQ : UnaryFn Q)
    (hf : (fun y => factor (pairFst y) (pairSnd y).length) ∈ FP)
    (hrep : ∀ z i, i < K z → factor z i = natJetStr (W z) (N z) (D z) (factors z i))
    (hq : ∀ z, Q z < natJetStateLength (N z) (D z)) :
    WordFn W fun z => natJetEntry (N z) (D z) (natMatrixJetLoop (N z) (factors z) (K z)) (Q z) := by
  have hp := natJetProductStr_mem_FP hW hN hD hK hf
  apply WordFn.read hp hW hQ
  · intro z
    exact natJetProductStr_eq (W z) (N z) (D z) (K z) (factor z) (factors z) (hrep z)
  · exact hq

/-- A dyadic word pair for a selected rational value or derivative of a finite matrix product. -/
def natJetLoopDyadicWords (n d B K q a : ℕ) (factors : ℕ → NatMatrixJet ℤ)
    (denominator : ℕ → ℤ) : List Bool :=
  dyadicWords (natJetEntry n d (natMatrixJetLoop n factors K) q)
    (∏ i ∈ Finset.range K, denominator i) a (natJetLoopBitBudget B n K)

/-- Selected dyadic numerators can use a larger common width for subsequent affine arithmetic. -/
theorem natJetLoopDyadicNumerator_wordFn {A B W N D K Q : List Bool → ℕ}
    {factor : List Bool → ℕ → List Bool} {factors : List Bool → ℕ → NatMatrixJet ℤ}
    {denominator : List Bool → ℕ → ℤ}
    (hA : UnaryFn A) (hW : UnaryFn W) (hN : UnaryFn N) (hD : UnaryFn D)
    (hK : UnaryFn K) (hQ : UnaryFn Q)
    (hf : (fun y => factor (pairFst y) (pairSnd y).length) ∈ FP)
    (hrep : ∀ z i, i < K z → factor z i = natJetStr (W z) (N z) (D z) (factors z i))
    (hnum : ∀ z i, i < K z → NatMatrixJetAbsBound (N z) (D z) (factors z i) ((2 : ℤ) ^ B z))
    (hden : WordFn (fun y => W (pairFst y)) fun y => denominator (pairFst y) (pairSnd y).length)
    (hdenbound : ∀ z i, i < K z → |denominator z i| ≤ (2 : ℤ) ^ B z)
    (hq : ∀ z, Q z < natJetStateLength (N z) (D z))
    (hwidth : ∀ z, natJetLoopWidth (A z) (B z) (N z) (K z) ≤ W z) :
    WordFn W fun z => dyadicNumerator
      (natJetEntry (N z) (D z) (natMatrixJetLoop (N z) (factors z) (K z)) (Q z))
      (∏ i ∈ Finset.range (K z), denominator z i) (A z) := by
  have hp := natJetLoopEntry_wordFn hW hN hD hK hQ hf hrep hq
  have ht := WordFn.prod hW hK hden
  exact dyadicNumerator_wordFn hA hp ht
    (fun z => natJetLoopEntry_abs_le (N z) (D z) (B z) (K z) (factors z) (hnum z) (hq z))
    (fun z => natJetLoopDenominator_abs_le (N z) (B z) (K z) (denominator z) (hdenbound z))
    hwidth

/-- The selected rational loop entry is the quotient of the accumulated integer data. -/
theorem natJetLoop_entry_ratio (n d K q : ℕ) (factors : ℕ → NatMatrixJet ℤ)
    (denominator : ℕ → ℤ) :
    ((natJetEntry n d (natMatrixJetLoop n factors K) q : ℤ) : ℚ) /
      (∏ i ∈ Finset.range K, denominator i : ℤ) =
        natJetEntry n d (natMatrixJetLoop n
          (fun i => natMatrixJetQuotient (factors i) (denominator i)) K) q := by
  have h := congrArg (fun J => natJetEntry n d J q)
    (natMatrixJetQuotient_loop n factors denominator K)
  rw [natJetEntry_quotient] at h
  exact h

/-- Decoded product outputs have less than one dyadic unit of error from the rational jet. -/
theorem natJetLoopDyadicWords_error (n d B K a : ℕ) (factors : ℕ → NatMatrixJet ℤ)
    (denominator : ℕ → ℤ)
    (hf : ∀ i < K, NatMatrixJetAbsBound n d (factors i) ((2 : ℤ) ^ B))
    (hd : ∀ i < K, 0 < denominator i) {q : ℕ} (hq : q < natJetStateLength n d) :
    |(rationalWordValue (natJetLoopWidth a B n K)
      (natJetLoopDyadicWords n d B K q a factors denominator) : ℝ) -
      (natJetEntry n d (natMatrixJetLoop n
        (fun i => natMatrixJetQuotient (factors i) (denominator i)) K) q : ℚ)| <
      (1 / 2 : ℝ) ^ a := by
  have hp := natJetLoopEntry_abs_le n d B K factors hf hq
  have hden : 0 < ∏ i ∈ Finset.range K, denominator i :=
    Finset.prod_pos (fun i hi => hd i (Finset.mem_range.mp hi))
  have hratio := congrArg (fun r : ℚ => (r : ℝ))
    (natJetLoop_entry_ratio n d K q factors denominator)
  simp only [Rat.cast_div, Rat.cast_intCast] at hratio
  have h := dyadicWords_error hp (∏ i ∈ Finset.range K, denominator i) hden a
  rw [hratio] at h
  exact h

end DyadicEvaluation
