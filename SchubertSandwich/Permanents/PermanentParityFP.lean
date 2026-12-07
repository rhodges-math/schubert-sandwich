import SchubertSandwich.Permanents.PermanentParity
import SchubertSandwich.Encodings.DeterminantParity
import SchubertSandwich.RelativizedClasses.DecisionBridge

/-! # Integer permanent oddness in polynomial time

The signed input reader and the certified Bareiss determinant test give a uniform
parity decider, including empty matrices and singular matrices.
-/

namespace Permanents

open Complexity Encodings LinearProgramming RelativizedClasses

private theorem signedDeterminantOdd_fpPred :
    FPPred (fun z => (signedMatrixEntries z).det % 2 = 1) := by
  let W := fun z => inverseWordWidth (weightedOrder z) (weightedWidth z) 0
  let X := fun z => matStr (W z) (signedEntry z) (weightedOrder z) (weightedOrder z)
  have hN := weightedOrder_unary
  have hU := weightedWidth_unary
  have hW : UnaryFn W := inverseWordWidth_unary hN hU (UnaryFn.const 0)
  have hN' := hN.comp pairFst_mem_FP
  have hentry : WordFn (fun q => W (pairFst q)) (fun q =>
      signedEntry (pairFst q) ((pairSnd q).length / weightedOrder (pairFst q))
        ((pairSnd q).length % weightedOrder (pairFst q))) :=
    signedEntry_wordFn pairFst_mem_FP (hW.comp pairFst_mem_FP) (UnaryFn.index.div hN')
      (UnaryFn.index.mod hN') (fun q => by
        dsimp only [W, inverseWordWidth]
        omega)
  have hX : X ∈ FP := matStr_mem_FP hN hN hentry
  exact determinantOdd_fpPred hW hN hX (fun _ => rfl)
    (fun z a _ b _ => abs_signedEntry_le z a b) (fun _ => le_rfl)

/-- Oddness of the integer permanent is decidable in polynomial time. -/
theorem integerPermanentOdd_mem_P : IntegerPermanentOdd ∈ P :=
  mem_P_of_fpPred (signedDeterminantOdd_fpPred.of_iff
    (fun z => (integerPermanentOdd_iff_det z).symm))

end Permanents
