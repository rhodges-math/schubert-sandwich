import SchubertSandwich.DyadicEvaluation.Rotations.GlobalPolarData

/-!
# Polynomial-time sparse global polar derivatives

Unary comparisons select the radial or angular local derivative coordinate. The four mixed
second derivative cases are selected by the same two comparisons in each global direction.
-/

namespace DyadicEvaluation

open RationalRotations Complexity LinearProgramming

/-- A global first derivative of a polar numerator entry is polynomial-time at common width. -/
theorem globalPolarFirst_wordFn (imag : Bool) {A T Tθ W R S I : List Bool → ℕ}
    {P Pθ : List Bool → ℤ} (hA : UnaryFn A) (hW : UnaryFn W)
    (hR : UnaryFn R) (hS : UnaryFn S) (hI : UnaryFn I)
    (hp : WordFn W P) (ht : WordFn W fun z => (T z : ℤ))
    (hpθ : WordFn W Pθ) (htθ : WordFn W fun z => (Tθ z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 25) ≤ W z) (i j : Fin 2) :
    WordFn W fun z => (globalPolarNumeratorJet imag (P z) (T z) (Pθ z) (Tθ z)
      (A z) (R z) (S z) i j).first (I z) := by
  have h := polarNumeratorJet_wordFn imag hA hW hp ht hpθ htθ hwidth i j
  have hz := WordFn.const hW 0
  have hangular := WordFn.ite (FPPred.eq hI hS) (h.2.1 1) hz
  have hresult := WordFn.ite (FPPred.eq hI hR) (h.2.1 0) hangular
  apply hresult.of_eq
  intro z
  dsimp only [globalPolarNumeratorJet, sparseJet]
  unfold polarDirectionLookup
  split_ifs <;> rfl

/-- Every global mixed second derivative of a polar numerator entry is polynomial-time. -/
theorem globalPolarSecond_wordFn (imag : Bool) {A T Tθ W R S I J : List Bool → ℕ}
    {P Pθ : List Bool → ℤ} (hA : UnaryFn A) (hW : UnaryFn W)
    (hR : UnaryFn R) (hS : UnaryFn S) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hp : WordFn W P) (ht : WordFn W fun z => (T z : ℤ))
    (hpθ : WordFn W Pθ) (htθ : WordFn W fun z => (Tθ z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 25) ≤ W z) (i j : Fin 2) :
    WordFn W fun z => (globalPolarNumeratorJet imag (P z) (T z) (Pθ z) (Tθ z)
      (A z) (R z) (S z) i j).second (I z) (J z) := by
  have h := polarNumeratorJet_wordFn imag hA hW hp ht hpθ htθ hwidth i j
  have hz := WordFn.const hW 0
  have hrow0 := WordFn.ite (FPPred.eq hJ hR) (h.2.2 0 0)
    (WordFn.ite (FPPred.eq hJ hS) (h.2.2 0 1) hz)
  have hrow1 := WordFn.ite (FPPred.eq hJ hR) (h.2.2 1 0)
    (WordFn.ite (FPPred.eq hJ hS) (h.2.2 1 1) hz)
  have hresult := WordFn.ite (FPPred.eq hI hR) hrow0
    (WordFn.ite (FPPred.eq hI hS) hrow1 hz)
  apply hresult.of_eq
  intro z
  dsimp only [globalPolarNumeratorJet, sparseJet]
  unfold polarDirectionLookup
  split_ifs <;> rfl

/-- A selected global polar derivative component is polynomial-time with variable directions. -/
theorem globalPolarComponent_wordFn (imag : Bool) (order : Fin 3)
    {A T Tθ W R S I J : List Bool → ℕ} {P Pθ : List Bool → ℤ}
    (hA : UnaryFn A) (hW : UnaryFn W) (hR : UnaryFn R) (hS : UnaryFn S)
    (hI : UnaryFn I) (hJ : UnaryFn J)
    (hp : WordFn W P) (ht : WordFn W fun z => (T z : ℤ))
    (hpθ : WordFn W Pθ) (htθ : WordFn W fun z => (Tθ z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 25) ≤ W z) (i j : Fin 2) :
    WordFn W fun z => jetComponent (globalPolarNumeratorJet imag (P z) (T z)
      (Pθ z) (Tθ z) (A z) (R z) (S z) i j) order (I z) (J z) := by
  fin_cases order
  · exact globalPolarNumeratorJet_wordFn imag hA hW hp ht hpθ htθ hwidth i j
  · exact globalPolarFirst_wordFn imag hA hW hR hS hI hp ht hpθ htθ hwidth i j
  · exact globalPolarSecond_wordFn imag hA hW hR hS hI hJ hp ht hpθ htθ hwidth i j

end DyadicEvaluation
