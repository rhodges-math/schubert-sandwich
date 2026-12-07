import SchubertSandwich.DyadicEvaluation.Rotations.FactorLoopBounds

/-!
# Polynomial-time dyadic outputs for mixed rotation products

The finite product evaluator consumes the concrete polar, phase and adjoint numerator states.
Polynomial-time metadata supplies the factor stream. One final dyadic division returns any
selected value, Jacobian or Hessian entry in polynomial time with polynomial output length.
-/

namespace DyadicEvaluation

open Complexity LinearProgramming

/-- Mixed-product dyadic numerators remain polynomial-time at a larger shared arithmetic width. -/
theorem rotationProductNumerator_wordFn
    {A L W N D K Q : List Bool → ℕ} {Phase Adjoint : List Bool → ℕ → Bool}
    {B R S T Tθ : List Bool → ℕ → ℕ} {P Pθ : List Bool → ℕ → ℤ}
    (hA : UnaryFn A) (hW : UnaryFn W) (hN : UnaryFn N) (hD : UnaryFn D)
    (hK : UnaryFn K) (hQ : UnaryFn Q)
    (hphase : FPPred fun y => Phase (pairFst y) (pairSnd y).length = true)
    (hadjoint : FPPred fun y => Adjoint (pairFst y) (pairSnd y).length = true)
    (hB : UnaryFn fun y => B (pairFst y) (pairSnd y).length)
    (hR : UnaryFn fun y => R (pairFst y) (pairSnd y).length)
    (hS : UnaryFn fun y => S (pairFst y) (pairSnd y).length)
    (hp : WordFn (fun y => W (pairFst y)) fun y => P (pairFst y) (pairSnd y).length)
    (ht : WordFn (fun y => W (pairFst y)) fun y => (T (pairFst y) (pairSnd y).length : ℤ))
    (hpθ : WordFn (fun y => W (pairFst y)) fun y => Pθ (pairFst y) (pairSnd y).length)
    (htθ : WordFn (fun y => W (pairFst y)) fun y => (Tθ (pairFst y) (pairSnd y).length : ℤ))
    (hfits : ∀ z i, i < K z → |P z i| ≤ (2 : ℤ) ^ L z ∧ T z i ≤ 2 ^ L z ∧
      |Pθ z i| ≤ (2 : ℤ) ^ L z ∧ Tθ z i ≤ 2 ^ L z)
    (hq : ∀ z, Q z < natJetStateLength (2 * N z) (D z))
    (hwidth : ∀ z, rotationProductWidth (A z) (L z) (N z) (K z) ≤ W z) :
    WordFn W fun z => rotationProductNumerator (N z) (D z) (K z) (Q z) (A z)
      (Phase z) (Adjoint z) (B z) (R z) (S z) (P z) (T z) (Pθ z) (Tθ z) := by
  have hprecision := productPrecision_unary hA ((UnaryFn.const 2).mul hN) hK
  unfold rotationProductNumerator
  apply natJetLoopDyadicNumerator_wordFn
    (factor := fun z i => natJetStr (W z) (2 * N z) (D z)
      (rotationFactorNumerator (Phase z i) (Adjoint z i) (N z)
        (B z i) (R z i) (S z i) (P z i) (T z i) (Pθ z i) (Tθ z i)
        (productPrecision (A z) (2 * N z) (K z))))
    (hA.add (UnaryFn.const 1)) hW ((UnaryFn.const 2).mul hN) hD hK hQ
  · exact rotationFactorStr_mem_FP hphase hadjoint (hprecision.comp pairFst_mem_FP)
      (hW.comp pairFst_mem_FP) (hN.comp pairFst_mem_FP) (hD.comp pairFst_mem_FP)
      hB hR hS hp ht hpθ htθ (fun y =>
        (rotationProductWidth_ge_arctan (A (pairFst y)) (L (pairFst y))
          (N (pairFst y)) (K (pairFst y))).trans (hwidth (pairFst y)))
  · intro z i _
    rfl
  · intro z i hi
    obtain ⟨hpi, hti, hpθi, htθi⟩ := hfits z i hi
    exact rotationProductFactor_abs_bound (Phase z i) (Adjoint z i) (N z)
      (B z i) (R z i) (S z i) (D z) (K z) hpi hti hpθi htθi (A z)
  · exact rotationFactorDenominator_wordFn hphase (hprecision.comp pairFst_mem_FP)
      (hW.comp pairFst_mem_FP) hp ht htθ
  · intro z i hi
    obtain ⟨hpi, hti, _, htθi⟩ := hfits z i hi
    exact rotationProductDenominator_abs_bound (Phase z i) (N z) (K z) hpi hti htθi (A z)
  · exact hq
  · exact hwidth

end DyadicEvaluation
