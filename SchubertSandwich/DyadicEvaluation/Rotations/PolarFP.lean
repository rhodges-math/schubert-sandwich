import SchubertSandwich.DyadicEvaluation.Rotations.PolarIntegerBounds

/-!
# Polynomial-time polar rotation derivative outputs

The common integer tables compute every real and imaginary rotation-entry derivative through
order two. Two signed words encode a selected numerator and the common denominator. Exact
decoding and the polar derivative error estimates give a concrete polynomial-time evaluator.
-/

namespace DyadicEvaluation

open Complexity LinearProgramming Encodings RationalRotations

/-- The common polar width contains all output integers and the factorial divisors. -/
def polarWidth (a L : ℕ) : ℕ := polarBitBudget a L + arctanWidth (a + 25) + 2

/-- The polar integer bit budget is polynomial-time in unary precision and input size. -/
theorem polarBitBudget_unary {A L : List Bool → ℕ} (hA : UnaryFn A) (hL : UnaryFn L) :
    UnaryFn fun z => polarBitBudget (A z) (L z) := by
  have hs := hL.add (UnaryFn.const 1)
  have hradial : UnaryFn (fun z => 64 * (L z + 1) ^ 2) :=
    ((UnaryFn.const 64).mul (hs.mul hs)).of_eq fun z => by rw [pow_two]
  have hangular : UnaryFn (fun z => angularBitBudget (A z + 6) (L z)) :=
    angularBitBudget_unary (hA.add (UnaryFn.const 6)) hL
  exact ((hradial.add hangular).add (UnaryFn.const 3)).of_eq fun _ => rfl

/-- The common integer polar denominator is polynomial-time at any common word width. -/
theorem polarCommonDenominator_wordFn {A T Tθ W : List Bool → ℕ} {P : List Bool → ℤ}
    (hA : UnaryFn A) (hW : UnaryFn W) (hp : WordFn W P)
    (ht : WordFn W fun z => (T z : ℤ)) (htθ : WordFn W fun z => (Tθ z : ℤ)) :
    WordFn W fun z => polarCommonDenominator (P z) (T z) (Tθ z) (A z) :=
  (radialCommonDenominator_wordFn hp ht).mul
    (angularDenominator_wordFn (hA.add (UnaryFn.const 6)) hW htθ)

/-- Every common-denominator polar numerator array is polynomial-time as signed words. -/
theorem polarNumeratorJet_wordFn (imag : Bool) {A T Tθ W : List Bool → ℕ}
    {P Pθ : List Bool → ℤ} (hA : UnaryFn A) (hW : UnaryFn W)
    (hp : WordFn W P) (ht : WordFn W fun z => (T z : ℤ))
    (hpθ : WordFn W Pθ) (htθ : WordFn W fun z => (Tθ z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 25) ≤ W z) (i j : Fin 2) :
    JetWordFn W (fun z => polarNumeratorJet imag (P z) (T z) (Pθ z) (Tθ z) (A z) i j) := by
  have hR := polarRadialNumeratorJet_wordFn false hp ht
  have hU := polarRadialNumeratorJet_wordFn true hp ht
  have hC := polarAngularNumeratorJet_wordFn false (hA.add (UnaryFn.const 6)) hW hpθ htθ
    (fun z => by simpa only [Nat.add_assoc] using hwidth z)
  have hS := polarAngularNumeratorJet_wordFn true (hA.add (UnaryFn.const 6)) hW hpθ htθ
    (fun z => by simpa only [Nat.add_assoc] using hwidth z)
  have hden := angularDenominator_wordFn (hA.add (UnaryFn.const 6)) hW htθ
  have hdiag := hR.mul_const hden
  have hcos := hU.mul hC
  have hsin := hU.mul hS
  have hzero : JetWordFn W (fun _ => (⟨0, fun _ => 0, fun _ _ => 0⟩ : SecondJet (Fin 2) ℤ)) :=
    ⟨WordFn.const hW 0, fun _ => WordFn.const hW 0, fun _ _ => WordFn.const hW 0⟩
  cases imag <;> fin_cases i <;> fin_cases j
  · exact hdiag
  · exact hcos.neg
  · exact hcos
  · exact hdiag
  · exact hzero
  · exact hsin
  · exact hsin
  · exact hzero

private theorem polar_budget_fits {a L : ℕ} {v : ℤ}
    (hv : |v| ≤ (2 : ℤ) ^ polarBitBudget a L) : Fits (polarWidth a L) v := by
  have hpos : (0 : ℤ) < 2 ^ polarBitBudget a L := by positivity
  have hv' : |v| < (2 : ℤ) ^ (polarBitBudget a L + 1) := by
    rw [pow_succ]
    linarith
  exact hv'.trans_le (pow_le_pow_right₀ (by norm_num) (by unfold polarWidth; omega))

end DyadicEvaluation
