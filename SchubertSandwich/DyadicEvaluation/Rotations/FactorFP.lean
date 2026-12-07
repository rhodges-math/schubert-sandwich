import SchubertSandwich.DyadicEvaluation.Rotations.FactorData
import SchubertSandwich.DyadicEvaluation.Rotations.EmbeddedPolarFP
import SchubertSandwich.DyadicEvaluation.Rotations.PhaseFactorFP

/-!
# Polynomial-time mixed factor streams

Polynomial-time metadata selects polar or phase factors and their adjoints. All matrix and
derivative indices vary with the encoded input. No reduced word or geometric datum is required
as an additional mathematical input to this neutral factor interface.
-/

namespace DyadicEvaluation

open RationalRotations Complexity LinearProgramming

/-- The mixed factor bit budget is polynomial-time in unary precision and input size. -/
theorem rotationFactorBitBudget_unary {A L : List Bool → ℕ} (hA : UnaryFn A) (hL : UnaryFn L) :
    UnaryFn fun z => rotationFactorBitBudget (A z) (L z) :=
  (polarBitBudget_unary hA hL).add (angularBitBudget_unary hA hL)

/-- Common mixed factor denominators are polynomial-time at the chosen shared width. -/
theorem rotationFactorDenominator_wordFn {Phase : List Bool → Bool}
    {A T Tθ W : List Bool → ℕ} {P : List Bool → ℤ}
    (hphase : FPPred fun z => Phase z = true) (hA : UnaryFn A) (hW : UnaryFn W)
    (hp : WordFn W P) (ht : WordFn W fun z => (T z : ℤ))
    (htθ : WordFn W fun z => (Tθ z : ℤ)) :
    WordFn W fun z => rotationFactorDenominator (Phase z) (P z) (T z) (Tθ z) (A z) :=
  WordFn.ite hphase (angularDenominator_wordFn hA hW htθ)
    (polarCommonDenominator_wordFn hA hW hp ht htθ)

/-- Mixed factor value and derivative entries are polynomial-time at variable matrix indices. -/
theorem rotationFactorComponent_wordFn (order : Fin 3) {Phase Adjoint : List Bool → Bool}
    {A T Tθ W N B R S I J U V : List Bool → ℕ} {P Pθ : List Bool → ℤ}
    (hphase : FPPred fun z => Phase z = true) (hadjoint : FPPred fun z => Adjoint z = true)
    (hA : UnaryFn A) (hW : UnaryFn W) (hN : UnaryFn N) (hB : UnaryFn B)
    (hR : UnaryFn R) (hS : UnaryFn S) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hU : UnaryFn U) (hV : UnaryFn V)
    (hp : WordFn W P) (ht : WordFn W fun z => (T z : ℤ))
    (hpθ : WordFn W Pθ) (htθ : WordFn W fun z => (Tθ z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 25) ≤ W z) :
    WordFn W fun z => jetComponent
      (rotationFactorNumerator (Phase z) (Adjoint z) (N z) (B z) (R z) (S z)
        (P z) (T z) (Pθ z) (Tθ z) (A z)) order (U z) (V z) (I z) (J z) := by
  have hwidth' : ∀ z, arctanWidth (A z + 19) ≤ W z := fun z =>
    (arctanWidth_mono (by omega)).trans (hwidth z)
  have hpole := embeddedPolarRealComponent_wordFn order hA hW hN hB hR hS hI hJ
    hU hV hp ht hpθ htθ hwidth
  have hphaseEntry := phaseFactorRealComponent_wordFn order hA hW hN hB hS hI hJ
    hU hV hpθ htθ hwidth'
  have hpoleT := embeddedPolarRealComponent_wordFn order hA hW hN hB hR hS hJ hI
    hU hV hp ht hpθ htθ hwidth
  have hphaseT := phaseFactorRealComponent_wordFn order hA hW hN hB hS hJ hI
    hU hV hpθ htθ hwidth'
  apply (WordFn.ite hadjoint (WordFn.ite hphase hphaseT hpoleT)
    (WordFn.ite hphase hphaseEntry hpole)).of_eq
  intro z
  cases Phase z <;> cases Adjoint z <;> fin_cases order <;>
    simp only [Bool.false_eq_true, ↓reduceIte, rotationFactorNumerator,
      jetComponent, natMatrixJetTranspose, phaseFactorNumerator, embeddedPolarNumerator,
      natMatrixJetOfEntries]

/-- Every row-major entry of a mixed factor numerator is polynomial-time. -/
theorem rotationFactorEntry_wordFn {Phase Adjoint : List Bool → Bool}
    {A T Tθ W N D B R S Q : List Bool → ℕ} {P Pθ : List Bool → ℤ}
    (hphase : FPPred fun z => Phase z = true) (hadjoint : FPPred fun z => Adjoint z = true)
    (hA : UnaryFn A) (hW : UnaryFn W) (hN : UnaryFn N) (hD : UnaryFn D)
    (hB : UnaryFn B) (hR : UnaryFn R) (hS : UnaryFn S) (hQ : UnaryFn Q)
    (hp : WordFn W P) (ht : WordFn W fun z => (T z : ℤ))
    (hpθ : WordFn W Pθ) (htθ : WordFn W fun z => (Tθ z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 25) ≤ W z) :
    WordFn W fun z => natJetEntry (2 * N z) (D z)
      (rotationFactorNumerator (Phase z) (Adjoint z) (N z) (B z) (R z) (S z)
        (P z) (T z) (Pθ z) (Tθ z) (A z)) (Q z) := by
  have hM := (UnaryFn.const 2).mul hN
  have hC := (hQ.div hM).div hM
  have hI := (hQ.div hM).mod hM
  have hJ := hQ.mod hM
  have hzero := UnaryFn.const 0
  have hvalue := rotationFactorComponent_wordFn 0 hphase hadjoint hA hW hN hB hR hS hI hJ
    hzero hzero hp ht hpθ htθ hwidth
  have hfirst := rotationFactorComponent_wordFn 1 hphase hadjoint hA hW hN hB hR hS hI hJ
    (hC.sub (UnaryFn.const 1)) hzero hp ht hpθ htθ hwidth
  have hrest := hC.sub (hD.add (UnaryFn.const 1))
  have hsecond := rotationFactorComponent_wordFn 2 hphase hadjoint hA hW hN hB hR hS hI hJ
    (hrest.div hD) (hrest.mod hD) hp ht hpθ htθ hwidth
  exact WordFn.ite (FPPred.eq hC hzero) hvalue
    (WordFn.ite (FPPred.le hC hD) hfirst hsecond)

/-- Complete encoded mixed factor states are polynomial-time uniformly in both dimensions. -/
theorem rotationFactorStr_mem_FP {Phase Adjoint : List Bool → Bool}
    {A T Tθ W N D B R S : List Bool → ℕ} {P Pθ : List Bool → ℤ}
    (hphase : FPPred fun z => Phase z = true) (hadjoint : FPPred fun z => Adjoint z = true)
    (hA : UnaryFn A) (hW : UnaryFn W) (hN : UnaryFn N) (hD : UnaryFn D)
    (hB : UnaryFn B) (hR : UnaryFn R) (hS : UnaryFn S)
    (hp : WordFn W P) (ht : WordFn W fun z => (T z : ℤ))
    (hpθ : WordFn W Pθ) (htθ : WordFn W fun z => (Tθ z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 25) ≤ W z) :
    (fun z => natJetStr (W z) (2 * N z) (D z)
      (rotationFactorNumerator (Phase z) (Adjoint z) (N z) (B z) (R z) (S z)
        (P z) (T z) (Pθ z) (Tθ z) (A z))) ∈ FP := by
  apply vecStr_mem_FP (natJetStateLength_unary ((UnaryFn.const 2).mul hN) hD)
  exact rotationFactorEntry_wordFn (hphase.comp pairFst_mem_FP) (hadjoint.comp pairFst_mem_FP)
    (hA.comp pairFst_mem_FP) (hW.comp pairFst_mem_FP) (hN.comp pairFst_mem_FP)
    (hD.comp pairFst_mem_FP) (hB.comp pairFst_mem_FP) (hR.comp pairFst_mem_FP)
    (hS.comp pairFst_mem_FP) UnaryFn.idx (hp.comp pairFst_mem_FP) (ht.comp pairFst_mem_FP)
    (hpθ.comp pairFst_mem_FP) (htθ.comp pairFst_mem_FP) (fun z => hwidth (pairFst z))

end DyadicEvaluation
