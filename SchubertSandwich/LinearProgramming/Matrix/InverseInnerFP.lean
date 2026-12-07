import SchubertSandwich.LinearProgramming.Matrix.InversePredicates

/-!
# Polynomial-time strict inner tests

The exact inner test consists of positive radius, inverse-row margins, inverse-coordinate
margins and all coordinate-row pair margins. Every comparison is cleared over integers.
-/

namespace LinearProgramming

open Complexity

/-- The four strict inner conditions evaluated through the safe total inverse outputs. -/
def inverseInnerTest (B : ℕ → ℕ → ℤ) (d : ℕ) (D R E : ℤ) (X : ℕ → ℤ) : Prop :=
  0 < R ∧
    (∀ j < d, 2 * safeInverseRowSum B d D j * E < safeInverseDen B d * R) ∧
    (∀ i < d, |safeInverseMulVecNum B d D X i| < safeInverseDen B d * R) ∧
    ∀ i < d, ∀ j < d, |safeInverseMulVecNum B d D X i| +
      2 * safeInverseRowSum B d D j * E < safeInverseDen B d * R

/-- Every exact cleared strict inner condition is uniformly polynomial-time. -/
theorem inverseInnerTest_fpPred {W D U V T Q RB EB Z : List Bool → ℕ}
    {Scale Radius Error : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ}
    {Encoded : List Bool → List Bool} {Vector : List Bool → ℕ → ℤ}
    (hW : UnaryFn W) (hD : UnaryFn D) (hScale : WordFn W Scale)
    (hRadius : WordFn W Radius) (hError : WordFn W Error)
    (hScaleBound : ∀ z, |Scale z| ≤ (2 : ℤ) ^ V z)
    (hRadiusBound : ∀ z, |Radius z| ≤ (2 : ℤ) ^ RB z)
    (hErrorBound : ∀ z, |Error z| ≤ (2 : ℤ) ^ EB z)
    (hEncoded : Encoded ∈ FP)
    (hrep : ∀ z, Encoded z = matStr (W z) (B z) (D z) (D z))
    (hB : ∀ z a, a < D z → ∀ b, b < D z → |B z a b| ≤ (2 : ℤ) ^ U z)
    (hVector : WordFn (fun y => W (pairFst y)) fun y =>
      Vector (pairFst y) (pairSnd y).length)
    (hVectorBound : ∀ z j, j < D z → |Vector z j| ≤ (2 : ℤ) ^ Z z)
    (hwidth : ∀ z, inverseTestWidth (D z) (U z) (V z) (T z) (Q z)
      (RB z) (EB z) (Z z) ≤ W z) :
    FPPred fun z => inverseInnerTest (B z) (D z) (Scale z) (Radius z) (Error z) (Vector z) := by
  have hbase : ∀ z, inverseWordWidth (D z) (U z) (V z) ≤ W z := fun z => by
    have h := inverseTestWidth_action (hwidth z)
    omega
  have hden := safeInverseDen_wordFn hW hD hEncoded hrep hB hbase
  have hrows (C : List Bool → List Bool) (I : List Bool → ℕ) (hC : C ∈ FP) (hI : UnaryFn I) :
      WordFn (fun z => W (C z)) fun z => safeInverseRowSum (B (C z)) (D (C z))
        (Scale (C z)) (I z) :=
    safeInverseRowSum_wordFn (hW.comp hC) (hD.comp hC) hI (hScale.comp hC)
      (fun z => hScaleBound (C z)) (mem_FP_comp hC hEncoded)
      (fun z => hrep (C z)) (fun z => hB (C z)) (fun z => hbase (C z))
  have haction (C : List Bool → List Bool) (I : List Bool → ℕ) (hC : C ∈ FP)
      (hI : UnaryFn I) : WordFn (fun z => W (C z)) fun z =>
      safeInverseMulVecNum (B (C z)) (D (C z)) (Scale (C z)) (Vector (C z)) (I z) :=
    safeInverseMulVecNum_wordFn (hW.comp hC) (hD.comp hC) hI (hScale.comp hC)
      (mem_FP_comp hC hEncoded) (fun z => hrep (C z)) (fun z => hB (C z))
      (fun z => hbase (C z)) (hVector.atIndex (mem_FP_comp pairFst_mem_FP hC) UnaryFn.idx)
  have habs (C : List Bool → List Bool) (I : List Bool → ℕ) (hC : C ∈ FP) (hI : UnaryFn I) :
      WordFn (fun z => W (C z)) fun z =>
      |safeInverseMulVecNum (B (C z)) (D (C z)) (Scale (C z)) (Vector (C z)) (I z)| :=
    (haction C I hC hI).abs (fun z => safeInverseMulVecNum_fits (hB (C z)) (Scale (C z))
      (hScaleBound (C z)) (Vector (C z)) (hVectorBound (C z))
      (inverseTestWidth_action (hwidth (C z))) (I z))
  have hpos := FPPred.pos_of_wordFn hRadius (fun z =>
    fits_of_abs_le_two_pow (hRadiusBound z) (by
      have h := hwidth z
      unfold inverseTestWidth at h
      omega))
  have hright := (hden.comp pairFst_mem_FP).mul (hRadius.comp pairFst_mem_FP)
  have hrowleft := ((WordFn.const (hW.comp pairFst_mem_FP) 2).mul
    (hrows pairFst (fun y => (pairSnd y).length) pairFst_mem_FP UnaryFn.idx)).mul
      (hError.comp pairFst_mem_FP)
  have hrowcmp := FPPred.lt_of_wordFn hrowleft hright (fun y =>
    inverseTest_innerRow_fits (hB (pairFst y)) (Scale (pairFst y))
      (hScaleBound (pairFst y)) (Radius (pairFst y)) (Error (pairFst y))
      (hRadiusBound (pairFst y)) (hErrorBound (pairFst y)) (hwidth (pairFst y))
      (pairSnd y).length)
  have hcoordcmp := FPPred.lt_of_wordFn
    (habs pairFst (fun y => (pairSnd y).length) pairFst_mem_FP UnaryFn.idx) hright (fun y =>
      inverseTest_innerCoord_fits (hB (pairFst y)) (Scale (pairFst y))
        (hScaleBound (pairFst y)) (Vector (pairFst y)) (hVectorBound (pairFst y))
        (Radius (pairFst y)) (hRadiusBound (pairFst y)) (hwidth (pairFst y))
        (pairSnd y).length)
  have hpairleft := (habs (fun y => pairFst (pairFst y))
    (fun y => (pairSnd (pairFst y)).length) ctx₂_mem_FP UnaryFn.idxOuter).add
      (((WordFn.const (hW.comp ctx₂_mem_FP) 2).mul
        (hrows (fun y => pairFst (pairFst y)) (fun y => (pairSnd y).length)
          ctx₂_mem_FP UnaryFn.idx)).mul (hError.comp ctx₂_mem_FP))
  have hpairright := (hden.comp ctx₂_mem_FP).mul (hRadius.comp ctx₂_mem_FP)
  have hpaircmp := FPPred.lt_of_wordFn hpairleft hpairright (fun y =>
    inverseTest_innerPair_fits (hB (pairFst (pairFst y))) (Scale (pairFst (pairFst y)))
      (hScaleBound (pairFst (pairFst y))) (Vector (pairFst (pairFst y)))
      (hVectorBound (pairFst (pairFst y))) (Radius (pairFst (pairFst y)))
      (Error (pairFst (pairFst y))) (hRadiusBound (pairFst (pairFst y)))
      (hErrorBound (pairFst (pairFst y))) (hwidth (pairFst (pairFst y)))
      (pairSnd (pairFst y)).length (pairSnd y).length)
  have hpairs := FPPred.forall_lt hD (FPPred.forall_lt (hD.comp pairFst_mem_FP) hpaircmp)
  simpa only [inverseInnerTest, pairFst_pair, pairSnd_pair, List.length_replicate,
    Function.comp_apply] using
    hpos.and ((FPPred.forall_lt hD hrowcmp).and ((FPPred.forall_lt hD hcoordcmp).and hpairs))

end LinearProgramming
