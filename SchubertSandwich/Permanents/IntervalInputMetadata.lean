import SchubertSandwich.Permanents.MatrixEncoding
import SchubertSandwich.Permanents.Interval
import Complexitylib.Classes.P.BoundedQuant

/-! # Polynomial-time graph counts from the input matrix

The edge count, vertex degrees and pool demands are bounded counts of input bits.
The active case consists of valid positive-rank matrices without isolated vertices.
-/

open Complexity Encodings LinearProgramming
open scoped BigOperators

namespace Permanents

/-- Count all true entries of a decoded square matrix. -/
def matrixEdgeCount (code : List Bool) : ℕ :=
  ((Finset.range (matrixOrder code * matrixOrder code)).filter fun q =>
    matrixBit code (q / matrixOrder code) (q % matrixOrder code) = true).card

private theorem matrixBit_pred {Z : List Bool → List Bool} {I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) :
    FPPred (fun z => matrixBit (Z z) (I z) (J z) = true) :=
  ⟨fun z => matrixBit (Z z) (I z) (J z), matrixBit_mem_FP hZ hI hJ, fun _ => Iff.rfl⟩

/-- Graph edge counts are computable in unary in polynomial time. -/
theorem matrixEdgeCount_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => matrixEdgeCount (Z z)) := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hN := matrixOrder_unary.comp hZ
  have hN' := hN.comp pairFst_mem_FP
  have hp := matrixBit_pred hZ' (UnaryFn.index.div hN') (UnaryFn.index.mod hN')
  refine ((hN.mul hN).count hp).of_eq fun z => ?_
  simp only [matrixEdgeCount, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate]

/-- The raw edge count equals the typed graph edge count. -/
theorem matrixEdgeCount_eq (code : List Bool) :
    matrixEdgeCount code = edgeCount (matrixEntries code (matrixOrder code)) := by
  let n := matrixOrder code
  let g : Fin n × Fin n → ℕ := fun p => if matrixBit code p.1.val p.2.val then 1 else 0
  calc
    _ = ∑ q : Fin (n * n), g (finProdFinEquiv.symm q) := by
      change matrixEdgeCount code = ∑ q : Fin (n * n),
        if matrixBit code (q.val / n) (q.val % n) then (1 : ℕ) else 0
      rw [Fin.sum_univ_eq_sum_range
        (fun q => if matrixBit code (q / n) (q % n) then (1 : ℕ) else 0) (n * n)]
      exact Finset.card_filter _ _
    _ = ∑ p : Fin n × Fin n, g p := by
      rw [← finProdFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply]
    _ = _ := by
      simp only [Fintype.sum_prod_type, g, edgeCount, leftDegree, matrixEntries]
      rfl

end Permanents
