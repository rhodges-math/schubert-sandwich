import SchubertSandwich.Permanents.SignedPermanentEncoding
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Integer permanent parity

The row-permutation products of a permanent and a determinant agree after reducing
the determinant signs modulo two. The wire retains the sign of the exact integer permanent.
-/

namespace Permanents

open Complexity

/-- The permanent and determinant of an integer matrix agree modulo two. -/
theorem permanent_modEq_det {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    Matrix.permanent A ≡ A.det [ZMOD 2] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  rw [Matrix.permanent, Matrix.det_apply', Int.cast_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp only [h, Units.val_one, Int.cast_one, one_mul]
  · have hneg : ((-1 : ℤ) : ZMod 2) = 1 := by decide
    rw [h, Int.cast_mul]
    change _ = ((-1 : ℤ) : ZMod 2) * _
    rw [hneg, one_mul]

/-- The signed integer permanent represented by the wire. -/
def integerPermanent (wire : List Bool) : ℤ := Matrix.permanent (signedMatrixEntries wire)

/-- The language of signed matrix wires whose integer permanent is odd. -/
def IntegerPermanentOdd : Language := {wire | integerPermanent wire % 2 = 1}

/-- Reading an odd permanent is exactly the determinant parity test. -/
theorem integerPermanentOdd_iff_det (wire : List Bool) :
    wire ∈ IntegerPermanentOdd ↔ (signedMatrixEntries wire).det % 2 = 1 := by
  change Matrix.permanent (signedMatrixEntries wire) % 2 = 1 ↔ _
  rw [show Matrix.permanent (signedMatrixEntries wire) % 2 =
    (signedMatrixEntries wire).det % 2 from permanent_modEq_det _]

end Permanents
