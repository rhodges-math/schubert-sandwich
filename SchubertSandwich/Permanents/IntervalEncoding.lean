import SchubertSandwich.Permanents.Interval
import SchubertSandwich.Permanents.MatrixEncoding
import SchubertSandwich.Encodings.BoundedSortingQuery

/-! # Checking and reading encoded interval rows -/

noncomputable section

namespace Permanents

open Complexity Encodings LinearProgramming
open scoped Classical

/-- A positive-dimensional encoded interval matrix. -/
def IntervalMatrixCode (code : List Bool) : Prop :=
  MatrixCodeValid code ∧ 0 < matrixOrder code ∧
    IsIntervalMatrix (matrixEntries code (matrixOrder code))

/-- The permanent on positive encoded interval matrices, extended by zero everywhere else. -/
def intervalPerm01 (code : List Bool) : ℕ :=
  if IntervalMatrixCode code then perm01 code else 0

/-- The interval oracle agrees with the unrestricted permanent on allowed queries. -/
theorem intervalPerm01_of_mem {code : List Bool} (h : IntervalMatrixCode code) :
    intervalPerm01 code = perm01 code := by
  unfold intervalPerm01
  rw [ite_eq_left h]

/-- Invalid interval queries have zero value. -/
theorem intervalPerm01_of_not_mem {code : List Bool} (h : ¬IntervalMatrixCode code) :
    intervalPerm01 code = 0 := by
  unfold intervalPerm01
  rw [ite_eq_right h]

/-- The first allowed column, or the dimension sentinel for an empty row. -/
def matrixRowFirst (code : List Bool) (row : ℕ) : ℕ :=
  firstIdx (fun j => matrixBit code row j = true) (matrixOrder code)

/-- The last allowed column, found by scanning the row in reverse. -/
def matrixRowLast (code : List Bool) (row : ℕ) : ℕ :=
  let lastColumn := matrixOrder code - 1
  lastColumn - firstIdx (fun j => matrixBit code row (lastColumn - j) = true)
    (matrixOrder code)

private theorem bitTrue_fpPred {Z : List Bool → List Bool} {I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) :
    FPPred (fun x => matrixBit (Z x) (I x) (J x) = true) :=
  FPPred.of_flag (matrixBit_mem_FP hZ hI hJ)

/-- A row's first allowed column can be computed in unary in polynomial time. -/
theorem matrixRowFirst_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun x => matrixRowFirst (Z x) (I x)) := by
  apply UnaryFn.firstIdx_of_iff (matrixOrder_unary.comp hZ)
    (bitTrue_fpPred (mem_FP_comp pairFst_mem_FP hZ) (hI.comp pairFst_mem_FP) UnaryFn.index)
  intro x j _
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- A row's last allowed column can be computed in unary in polynomial time. -/
theorem matrixRowLast_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun x => matrixRowLast (Z x) (I x)) := by
  have hn := matrixOrder_unary.comp hZ
  have hlast := hn.sub (UnaryFn.const 1)
  have hcol := (hlast.comp pairFst_mem_FP).sub UnaryFn.index
  have hf := UnaryFn.firstIdx_of_iff hn
    (bitTrue_fpPred (mem_FP_comp pairFst_mem_FP hZ) (hI.comp pairFst_mem_FP) hcol)
    (p := fun x j => matrixBit (Z x) (I x) (matrixOrder (Z x) - 1 - j) = true) (by
      intro x j _
      simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate])
  exact hlast.sub hf

private def intervalBits (code : List Bool) : Prop :=
  ∀ i < matrixOrder code, ∀ a < matrixOrder code, ∀ b < matrixOrder code, ∀ c < matrixOrder code,
    a ≤ b → b ≤ c → matrixBit code i a = true → matrixBit code i c = true →
      matrixBit code i b = true

private theorem intervalBits_fpPred : FPPred intervalBits := by
  have hp₂ := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hp₃ := mem_FP_comp hp₂ pairFst_mem_FP
  have hbase := mem_FP_comp hp₃ pairFst_mem_FP
  have hi := UnaryFn.index.comp hp₃
  have ha := UnaryFn.index.comp hp₂
  have hb := UnaryFn.index.comp pairFst_mem_FP
  have hc := UnaryFn.index
  have hshape := (FPPred.le ha hb).and (FPPred.le hb hc)
  have hends := (bitTrue_fpPred hbase hi ha).and (bitTrue_fpPred hbase hi hc)
  have hcell := (hshape.and hends).not.or (bitTrue_fpPred hbase hi hb)
  have hn1 := matrixOrder_unary.comp pairFst_mem_FP
  have hn2 := hn1.comp pairFst_mem_FP
  have hn3 := hn2.comp pairFst_mem_FP
  have hall := FPPred.forall_lt matrixOrder_unary
    (FPPred.forall_lt hn1 (FPPred.forall_lt hn2 (FPPred.forall_lt hn3 hcell)))
  apply hall.of_iff
  intro code
  simp only [intervalBits, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate, ← imp_iff_not_or, and_imp]

private theorem intervalBits_iff (code : List Bool) :
    intervalBits code ↔ IsIntervalMatrix (matrixEntries code (matrixOrder code)) := by
  constructor
  · intro h i a b c hab hbc hleft hright
    exact h i.val i.isLt a.val a.isLt b.val b.isLt c.val c.isLt hab hbc hleft hright
  · intro h i hi a ha b hb c hc hab hbc hleft hright
    exact h ⟨i, hi⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc hleft hright

/-- Interval syntax, rank and row convexity together are decidable in polynomial time. -/
theorem intervalMatrixCode_fpPred : FPPred IntervalMatrixCode :=
  (matrixCodeValid_fpPred.and
    ((FPPred.lt (UnaryFn.const 0) matrixOrder_unary).and intervalBits_fpPred)).of_iff
    fun code => and_congr_right fun _ => and_congr_right fun _ => intervalBits_iff code

end Permanents
