import SchubertSandwich.Permanents.MatrixCNFMatching
import SchubertSandwich.Permanents.IntervalInputMetadata
import SchubertSandwich.Encodings.BoundedSortingQuery

/-! # Reading the numbered true entries of a Boolean input matrix

A variable is indexed by the number of true entries preceding its cell.
A bounded scan inverts this index, so rows and columns can read their incident
variables in a common order.
-/

namespace Permanents

open Complexity LinearProgramming
open scoped BigOperators

private def flatMatrixBit (code : List Bool) (p : ℕ) : Bool :=
  matrixBit code (p / matrixOrder code) (p % matrixOrder code)

private theorem flatMatrixBit_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (p : Fin (n * n)) :
    flatMatrixBit (matrixCode A) p.val =
      A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
  unfold flatMatrixBit
  rw [matrixOrder_matrixCode]
  exact congrFun (congrFun (matrixEntries_matrixCode A)
    (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2

/-- The number of true input cells before a row-major position. -/
def matrixPrefixRank (code : List Bool) (p : ℕ) : ℕ :=
  ((Finset.range (matrixOrder code * matrixOrder code)).filter
    fun q => q < p ∧ flatMatrixBit code q = true).card

private theorem flatMatrixBit_fpPred {Z : List Bool → List Bool} {P : List Bool → ℕ}
    (hZ : Z ∈ FP) (hP : UnaryFn P) :
    FPPred (fun z => flatMatrixBit (Z z) (P z) = true) := by
  have hn := matrixOrder_unary.comp hZ
  have hb := matrixBit_mem_FP hZ (hP.div hn) (hP.mod hn)
  exact (FPPred.getBit hb (UnaryFn.const 0)).of_iff fun _ => Iff.rfl

private theorem matrixPrefixRank_unary {Z : List Bool → List Bool} {P : List Bool → ℕ}
    (hZ : Z ∈ FP) (hP : UnaryFn P) : UnaryFn (fun z => matrixPrefixRank (Z z) (P z)) := by
  have hsize := (matrixOrder_unary.mul matrixOrder_unary).comp hZ
  have hbit := flatMatrixBit_fpPred (mem_FP_comp pairFst_mem_FP hZ) UnaryFn.index
  have htest := (FPPred.lt UnaryFn.index (hP.comp pairFst_mem_FP)).and hbit
  refine (hsize.count htest).of_eq fun z => ?_
  simp only [matrixPrefixRank, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate]

private theorem matrixPrefixRank_code {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (e : Edge A) :
    matrixPrefixRank (matrixCode A) (finProdFinEquiv e.val).val =
      (matrixVariableEquiv A e).val := by
  rw [matrixVariableEquiv_val, matrixPrefixRank, matrixOrder_matrixCode, Finset.card_filter,
    Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro p _
  rw [flatMatrixBit_eq A p]
  rfl

/-- The position of a variable is the first true input cell with the specified prefix rank. -/
def matrixVariablePosition (code : List Bool) (variableIndex : ℕ) : ℕ :=
  firstIdx (fun p => flatMatrixBit code p = true ∧ matrixPrefixRank code p = variableIndex)
    (matrixOrder code * matrixOrder code)

/-- A variable position can be found by a polynomial-time bounded search. -/
theorem matrixVariablePosition_unary {Z : List Bool → List Bool} {V : List Bool → ℕ}
    (hZ : Z ∈ FP) (hV : UnaryFn V) : UnaryFn (fun z => matrixVariablePosition (Z z) (V z)) := by
  have hcode := mem_FP_comp pairFst_mem_FP hZ
  have hrank := matrixPrefixRank_unary hcode UnaryFn.index
  have ht := (flatMatrixBit_fpPred hcode UnaryFn.index).and
    (FPPred.eq hrank (hV.comp pairFst_mem_FP))
  refine UnaryFn.firstIdx_of_iff ((matrixOrder_unary.mul matrixOrder_unary).comp hZ) ht ?_
  intro z p _
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The bounded position search recovers every numbered true cell. -/
theorem matrixVariablePosition_code {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (e : Edge A) :
    matrixVariablePosition (matrixCode A) (matrixVariableEquiv A e).val =
      (finProdFinEquiv e.val).val := by
  let p := finProdFinEquiv e.val
  let pred q := flatMatrixBit (matrixCode A) q = true ∧
    matrixPrefixRank (matrixCode A) q = (matrixVariableEquiv A e).val
  have hp : pred p.val := by
    refine ⟨?_, matrixPrefixRank_code A e⟩
    rw [flatMatrixBit_eq, Equiv.symm_apply_apply]
    exact e.property
  rw [matrixVariablePosition, matrixOrder_matrixCode]
  change firstIdx pred (n * n) = p.val
  have hf : firstIdx pred (n * n) < n * n := firstIdx_lt_iff.mpr ⟨p.val, p.isLt, hp⟩
  let q : Fin (n * n) := ⟨firstIdx pred (n * n), hf⟩
  have hq : pred q.val := firstIdx_spec hf
  let k := finProdFinEquiv.symm q
  have hk : A k.1 k.2 = true := (flatMatrixBit_eq A q).symm.trans hq.1
  let l : Edge A := ⟨k, hk⟩
  have hpos : finProdFinEquiv l.val = q := Equiv.apply_symm_apply _ _
  have hr := matrixPrefixRank_code A l
  rw [hpos, hq.2] at hr
  have he := (matrixVariableEquiv A).injective (Fin.ext hr)
  calc
    firstIdx pred (n * n) = q.val := rfl
    _ = (finProdFinEquiv l.val).val := congrArg Fin.val hpos.symm
    _ = p.val := congrArg (fun x : Edge A => (finProdFinEquiv x.val).val) he.symm

end Permanents
