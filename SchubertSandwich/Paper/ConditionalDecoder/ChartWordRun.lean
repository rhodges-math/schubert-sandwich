import SchubertSandwich.Paper.ConditionalDecoder.MatrixProductTable
import SchubertSandwich.Paper.ConditionalDecoder.ChartContextFold

/-! # Polynomial-time bounded fold of the canonical matrix word -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- The gate budget is the identity cost plus one factor and one multiply for each letter. -/
def chartWordGateBudget (n m : ℕ) : ℕ := 2 + m * (64 + (8 * n + 2))

/-- The immutable context provides the rank and coordinate count of the matrix product. -/
def chartWordCombine (context a b : List Bool) : List Bool :=
  chartMatrixMultiply (pairFst context).length (pairSnd context).length a b

/-- The work bound contains all suffix matrices, and the loop needs only a row-major rank ruler. -/
def chartWordRun (n coordinates count : ℕ) (base table : List Bool) : List Bool :=
  chartContextRun chartWordCombine base (pair (List.replicate n true) (List.replicate
    coordinates true))
    table (List.replicate (chartBundleBudget coordinates (n * n * 2) (chartWordGateBudget n
      count) 4) true)

/-- An ordered table of factors can be folded in polynomial time with its independent identity. -/
theorem chartWordRun_mem_FP {N C M : List Bool → ℕ} {I F : List Bool → List Bool}
    (hn : UnaryFn N) (hc : UnaryFn C) (hm : UnaryFn M) (hi : I ∈ FP) (hf : F ∈ FP) :
    (fun x => chartWordRun (N x) (C x) (M x) (I x) (F x)) ∈ FP := by
  have hp := (hn.mul hn).mul (UnaryFn.const 2)
  have hs := (UnaryFn.const 2).add
    (hm.mul ((UnaryFn.const 64).add (((UnaryFn.const 8).mul hn).add (UnaryFn.const 2))))
  have cap := chartBundleBudget_unary hc hp hs (UnaryFn.const 4)
  apply chartContextRun_mem_FP chartWordCombine
    (hc := mem_FP_pair hn.mem_FP hc.mem_FP) (ht := hf) (hb := cap.mem_FP) (he := hi)
  intro X A B hx ha hb
  exact chartMatrixMultiply_mem_FP (UnaryFn.length (mem_FP_comp hx pairFst_mem_FP))
    (UnaryFn.length (mem_FP_comp hx pairSnd_mem_FP)) ha hb

end Sandwich
