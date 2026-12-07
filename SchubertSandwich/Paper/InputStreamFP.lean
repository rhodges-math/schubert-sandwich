import SchubertSandwich.Paper.InputStreamProduct
import SchubertSandwich.DyadicEvaluation.Rotations.FactorLoopFP

/-!
# Polynomial-time parsed-stream integer outputs

Canonical word labels and factor positions are computed internally from the three input
lists. Source-coordinate queries are provided by the fixed binary field producers.
-/

noncomputable section

namespace Sandwich

open Complexity LinearProgramming DyadicEvaluation

attribute [local irreducible] inputDimension inputWordLength inputWordLabel inputOccurrenceCount
  tailWord tailOccurrenceOffset factorStreamLength firstWordQuery streamIsPhase streamIsAdjoint
  streamActive streamRadial streamAngular

/-- A uniform working width also covers empty parsed lists and out-of-range queries. -/
def inputStreamTotalWidth (third : Bool) (z : List Bool) (a L : ℕ) : ℕ :=
  rotationProductWidth a L (max 1 (inputDimension z)) (factorStreamLength third z)

/-- The working width of total parsed-stream queries is polynomial-time. -/
theorem inputStreamTotalWidth_unary (third : Bool) {A L : List Bool → ℕ}
    {Z : List Bool → List Bool} (hA : UnaryFn A) (hL : UnaryFn L) (hZ : Z ∈ FP) :
    UnaryFn fun z => inputStreamTotalWidth third (Z z) (A z) (L z) :=
  rotationProductWidth_unary hA hL ((UnaryFn.const 1).max (inputDimension_unary hZ))
    (factorStreamLength_unary third hZ)

/-- Every natural query of the sole parsed-stream numerator is polynomial-time, with zero
outside its encoded state. Positive rank and a clamped query are internal program parameters. -/
theorem inputStreamNumerator_total_wordFn (third : Bool)
    {A L W D Q : List Bool → ℕ} {Z : List Bool → List Bool}
    {P : List Bool → ℕ → ℤ} {T : List Bool → ℕ → ℕ}
    (hA : UnaryFn A) (hW : UnaryFn W) (hD : UnaryFn D) (hQ : UnaryFn Q) (hZ : Z ∈ FP)
    (hP : WordFn (fun y => W (pairFst y)) fun y => P (pairFst y) (pairSnd y).length)
    (hT : WordFn (fun y => W (pairFst y)) fun y => (T (pairFst y) (pairSnd y).length : ℤ))
    (hfits : ∀ z q, |P z q| ≤ (2 : ℤ) ^ L z ∧ T z q ≤ 2 ^ L z)
    (hwidth : ∀ z, inputStreamTotalWidth third (Z z) (A z) (L z) ≤ W z) :
    WordFn W fun z => inputStreamNumerator third (Z z) (D z) (Q z) (A z) (P z) (T z) := by
  let N : List Bool → ℕ := fun z => max 1 (inputDimension (Z z))
  let Q' : List Bool → ℕ := fun z => min (Q z) (natJetStateLength (2 * N z) (D z) - 1)
  have hN : UnaryFn N := (UnaryFn.const 1).max (inputDimension_unary hZ)
  have hQ' : UnaryFn Q' := hQ.min
    ((natJetStateLength_unary ((UnaryFn.const 2).mul hN) hD).sub (UnaryFn.const 1))
  have hpositive (z : List Bool) : 0 < natJetStateLength (2 * N z) (D z) := by
    have hn : 0 < N z := lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _)
    unfold natJetStateLength
    positivity
  have hq' (z : List Bool) : Q' z < natJetStateLength (2 * N z) (D z) := by
    exact (Nat.min_le_right _ _).trans_lt (Nat.sub_lt (hpositive z) (by decide))
  have hraw := rotationProductNumerator_wordFn (A := A) (L := L) (W := W) (D := D)
    (Q := Q') (N := N) (K := fun z => factorStreamLength third (Z z))
    (Phase := fun z => streamIsPhase third (Z z))
    (Adjoint := fun z => streamIsAdjoint third (Z z))
    (B := fun z => streamActive third (Z z)) (R := fun z => streamRadial third (Z z))
    (S := fun z => streamAngular third (Z z))
    (P := fun z k => P z (streamRadial third (Z z) k))
    (T := fun z k => T z (streamRadial third (Z z) k))
    (Pθ := fun z k => P z (streamAngular third (Z z) k))
    (Tθ := fun z k => T z (streamAngular third (Z z) k))
    hA hW hN hD (factorStreamLength_unary third hZ) hQ'
    (streamIsPhase_fpPred third hZ) (streamIsAdjoint_fpPred third hZ)
    (streamActive_unary third hZ) (streamRadial_unary third hZ) (streamAngular_unary third hZ)
    (hP.atIndex pairFst_mem_FP (streamRadial_unary third hZ))
    (WordFn.atIndex (W := W) (f := fun z q => (T z q : ℤ)) hT pairFst_mem_FP
      (streamRadial_unary third hZ))
    (hP.atIndex pairFst_mem_FP (streamAngular_unary third hZ))
    (WordFn.atIndex (W := W) (f := fun z q => (T z q : ℤ)) hT pairFst_mem_FP
      (streamAngular_unary third hZ))
    (fun z _ _ => ⟨(hfits z _).1, (hfits z _).2, (hfits z _).1, (hfits z _).2⟩)
    hq' hwidth
  have htest : FPPred fun z => Q z < natJetStateLength (2 * inputDimension (Z z)) (D z) :=
    FPPred.lt hQ (natJetStateLength_unary
      ((UnaryFn.const 2).mul (inputDimension_unary hZ)) hD)
  apply (WordFn.ite htest hraw (WordFn.zero hW)).of_eq
  intro z
  unfold inputStreamNumerator
  split_ifs with hq
  · have hn : 1 ≤ inputDimension (Z z) := by
      by_contra h
      have hz : inputDimension (Z z) = 0 := by omega
      simp only [hz, mul_zero, natJetStateLength, mul_zero] at hq
      omega
    have hn' : N z = inputDimension (Z z) := max_eq_right hn
    have hq'' : Q' z = Q z := by
      dsimp only [Q']
      rw [hn', Nat.min_eq_left]
      omega
    rw [hn', hq'']
  · rfl

end Sandwich
