import SchubertSandwich.LinearProgramming.Matrix.InversePredicates
import Complexitylib.Classes.P.BoundedQuant

/-! # Cleared closed inverse-box comparisons -/

namespace LinearProgramming

open Complexity

/-- Compare each inverse coordinate against a row realizing the required nonnegative margin. -/
def inverseOuterTest (B : ℕ → ℕ → ℤ) (d : ℕ) (D R E : ℤ) (X : ℕ → ℤ) : Prop :=
  ∀ i < d, ∃ j < d, |safeInverseMulVecNum B d D X i| ≤
    safeInverseDen B d * R + safeInverseRowSum B d D j * E

private theorem outerComparison_fits {B : ℕ → ℕ → ℤ} {d u v t q r e x W : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (X : ℕ → ℤ) (hX : ∀ j < d, |X j| ≤ (2 : ℤ) ^ x)
    (R E : ℤ) (hR : |R| ≤ (2 : ℤ) ^ r) (hE : |E| ≤ (2 : ℤ) ^ e)
    (hW : inverseTestWidth d u v t q r e x ≤ W) (i j : ℕ) :
    Fits W (|safeInverseMulVecNum B d D X i| -
      (safeInverseDen B d * R + safeInverseRowSum B d D j * E)) := by
  have hleft := abs_abs_le_two_pow (safeInverseMulVecNum_abs_le hB D hD X hX i)
  have hright := abs_add_le_two_pow (abs_mul_le_two_pow (safeInverseDen_abs_le hB) hR)
    (abs_mul_le_two_pow (safeInverseRowSum_abs_le hB D hD j) hE)
  apply fits_of_abs_le_two_pow (abs_sub_le_two_pow hleft hright)
  unfold inverseTestWidth inverseWordWidth at hW
  omega

/-- The closed inverse-box test is polynomial-time using cleared word comparisons. -/
theorem inverseOuterTest_fpPred {W D U V T Q RB EB Z : List Bool → ℕ}
    {Scale Radius Error : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ}
    {Encoded : List Bool → List Bool} {Vector : List Bool → ℕ → ℤ}
    (hW : UnaryFn W) (hD : UnaryFn D) (hScale : WordFn W Scale)
    (hRadius : WordFn W Radius) (hError : WordFn W Error)
    (hScaleBound : ∀ z, |Scale z| ≤ (2 : ℤ) ^ V z)
    (hRadiusBound : ∀ z, |Radius z| ≤ (2 : ℤ) ^ RB z)
    (hErrorBound : ∀ z, |Error z| ≤ (2 : ℤ) ^ EB z)
    (hEncoded : Encoded ∈ FP) (hrep : ∀ z, Encoded z = matStr (W z) (B z) (D z) (D z))
    (hB : ∀ z a, a < D z → ∀ b, b < D z → |B z a b| ≤ (2 : ℤ) ^ U z)
    (hVector : WordFn (fun y => W (pairFst y)) fun y =>
      Vector (pairFst y) (pairSnd y).length)
    (hVectorBound : ∀ z j, j < D z → |Vector z j| ≤ (2 : ℤ) ^ Z z)
    (hwidth : ∀ z, inverseTestWidth (D z) (U z) (V z) (T z) (Q z)
      (RB z) (EB z) (Z z) ≤ W z) :
    FPPred fun z => inverseOuterTest (B z) (D z) (Scale z) (Radius z) (Error z) (Vector z) := by
  let ctx := fun y : List Bool => pairFst (pairFst y)
  have hctx : ctx ∈ FP := ctx₂_mem_FP
  have hbase : ∀ z, inverseWordWidth (D z) (U z) (V z) ≤ W z := fun z => by
    have h := inverseTestWidth_action (hwidth z)
    omega
  have hden := safeInverseDen_wordFn hW hD hEncoded hrep hB hbase
  have hrows := safeInverseRowSum_wordFn (hW.comp hctx) (hD.comp hctx) UnaryFn.idx
    (hScale.comp hctx) (fun y => hScaleBound (ctx y)) (mem_FP_comp hctx hEncoded)
    (fun y => hrep (ctx y)) (fun y => hB (ctx y)) (fun y => hbase (ctx y))
  have haction := safeInverseMulVecNum_wordFn (Vector := fun y i => Vector (ctx y) i)
    (hW.comp hctx) (hD.comp hctx) UnaryFn.idxOuter
    (hScale.comp hctx) (mem_FP_comp hctx hEncoded) (fun y => hrep (ctx y))
    (fun y => hB (ctx y)) (fun y => hbase (ctx y))
    (hVector.atIndex (C := fun y => ctx (pairFst y))
      (mem_FP_comp (f := pairFst) (g := ctx) pairFst_mem_FP hctx) UnaryFn.idx)
  have habs := haction.abs (fun y => safeInverseMulVecNum_fits (hB (ctx y)) (Scale (ctx y))
    (hScaleBound (ctx y)) (Vector (ctx y)) (hVectorBound (ctx y))
    (inverseTestWidth_action (hwidth (ctx y))) (pairSnd (pairFst y)).length)
  have hright := ((hden.comp hctx).mul (hRadius.comp hctx)).add (hrows.mul (hError.comp hctx))
  have hcmp := FPPred.le_of_wordFn habs hright (fun y =>
    outerComparison_fits (hB (ctx y)) (Scale (ctx y)) (hScaleBound (ctx y))
      (Vector (ctx y)) (hVectorBound (ctx y)) (Radius (ctx y)) (Error (ctx y))
      (hRadiusBound (ctx y)) (hErrorBound (ctx y)) (hwidth (ctx y))
      (pairSnd (pairFst y)).length (pairSnd y).length)
  have hboth := FPPred.forall_lt hD (FPPred.exists_lt (hD.comp pairFst_mem_FP) hcmp)
  simpa only [ctx, inverseOuterTest, pairFst_pair, pairSnd_pair, List.length_replicate,
    Function.comp_apply] using hboth

end LinearProgramming
