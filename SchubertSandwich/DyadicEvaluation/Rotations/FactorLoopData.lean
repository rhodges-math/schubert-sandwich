import SchubertSandwich.DyadicEvaluation.Rotations.FactorFP
import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetLoopWords
import SchubertSandwich.DyadicEvaluation.ProductPrecision

/-!
# Concrete finite rotation product outputs

Every factor is computed at polynomial guard precision. The integer matrix derivative loop
uses a common polynomial width, and one final signed dyadic truncation gives the output words.
-/

namespace DyadicEvaluation

open RationalRotations Complexity LinearProgramming Encodings

/-- The integer budget also contains all factorial divisors used to compute each factor. -/
def rotationProductBitBudget (a L n K : ℕ) : ℕ :=
  rotationFactorBitBudget (productPrecision a (2 * n) K) L +
    arctanWidth (productPrecision a (2 * n) K + 25)

/-- One signed-word width for factor production, matrix accumulation, and dyadic truncation. -/
def rotationProductWidth (a L n K : ℕ) : ℕ :=
  natJetLoopWidth (a + 1) (rotationProductBitBudget a L n K) (2 * n) K

/-- The product word width contains every divisor required by its factor programs. -/
theorem rotationProductWidth_ge_arctan (a L n K : ℕ) :
    arctanWidth (productPrecision a (2 * n) K + 25) ≤ rotationProductWidth a L n K := by
  have hB : rotationProductBitBudget a L n K ≤
      (rotationProductBitBudget a L n K + 2 * n + 2) * (K + 1) := by
    exact (by omega : rotationProductBitBudget a L n K ≤
      rotationProductBitBudget a L n K + 2 * n + 2).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have hA : arctanWidth (productPrecision a (2 * n) K + 25) ≤
      rotationProductBitBudget a L n K := Nat.le_add_left _ _
  unfold rotationProductWidth natJetLoopWidth dyadicWidth natJetLoopBitBudget
  omega

/-- The guarded integer factor budget is polynomial-time in all unary size parameters. -/
theorem rotationProductBitBudget_unary {A L N K : List Bool → ℕ}
    (hA : UnaryFn A) (hL : UnaryFn L) (hN : UnaryFn N) (hK : UnaryFn K) :
    UnaryFn fun z => rotationProductBitBudget (A z) (L z) (N z) (K z) := by
  have hprecision := productPrecision_unary hA ((UnaryFn.const 2).mul hN) hK
  exact (rotationFactorBitBudget_unary hprecision hL).add
    (arctanWidth_unary (hprecision.add (UnaryFn.const 25)))

/-- The single working word width for the entire rotation product is polynomial-time. -/
theorem rotationProductWidth_unary {A L N K : List Bool → ℕ}
    (hA : UnaryFn A) (hL : UnaryFn L) (hN : UnaryFn N) (hK : UnaryFn K) :
    UnaryFn fun z => rotationProductWidth (A z) (L z) (N z) (K z) :=
  natJetLoopWidth_unary (hA.add (UnaryFn.const 1))
    (rotationProductBitBudget_unary hA hL hN hK) ((UnaryFn.const 2).mul hN) hK

/-- The integer dyadic numerator used by a selected mixed-product output. -/
def rotationProductNumerator (n d K q a : ℕ) (phase adjoint : ℕ → Bool)
    (active radial angular : ℕ → ℕ) (p : ℕ → ℤ) (t : ℕ → ℕ)
    (pθ : ℕ → ℤ) (tθ : ℕ → ℕ) : ℤ :=
  let A := productPrecision a (2 * n) K
  dyadicNumerator
    (natJetEntry (2 * n) d (natMatrixJetLoop (2 * n)
      (fun i => rotationFactorNumerator (phase i) (adjoint i) n (active i) (radial i) (angular i)
        (p i) (t i) (pθ i) (tθ i) A) K) q)
    (∏ i ∈ Finset.range K, rotationFactorDenominator (phase i) (p i) (t i) (tθ i) A) (a + 1)

/-- A selected dyadic value or derivative output of a concrete mixed rotation factor stream. -/
def rotationProductWords (n d K q a L : ℕ) (phase adjoint : ℕ → Bool)
    (active radial angular : ℕ → ℕ) (p : ℕ → ℤ) (t : ℕ → ℕ)
    (pθ : ℕ → ℤ) (tθ : ℕ → ℕ) : List Bool :=
  let A := productPrecision a (2 * n) K
  natJetLoopDyadicWords (2 * n) d (rotationProductBitBudget a L n K) K q (a + 1)
    (fun i => rotationFactorNumerator (phase i) (adjoint i) n (active i) (radial i) (angular i)
      (p i) (t i) (pθ i) (tθ i) A)
    (fun i => rotationFactorDenominator (phase i) (p i) (t i) (tθ i) A)

end DyadicEvaluation
