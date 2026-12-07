import SchubertSandwich.Paper.ConditionalDecoder.ChartBundleLoopSpec

/-! # A common width for every suffix of a polynomial-size expression family -/

noncomputable section

namespace Sandwich

open Complexity Encodings

private theorem list_drop_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (start : ℕ) :
    (List.ofFn f).drop start = List.ofFn (fun j : Fin (n - start) =>
      f ⟨start + j.val, by have := j.isLt; omega⟩) := by
  apply List.ext_getElem
  · rw [List.length_drop, List.length_ofFn, List.length_ofFn]
  · intro i hi hj
    rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]

/-- Bound a suffix's literal and pointer fields by a single unary width. -/
def chartBundleFieldWidth (coordinates expressions gates literals : ℕ) : ℕ :=
  coordinates + expressions * gates + literals + 1

/-- Bound both arithmetic and output descriptors of the compiled family. -/
def chartBundleBudget (coordinates expressions gates literals : ℕ) : ℕ :=
  let W := chartBundleFieldWidth coordinates expressions gates literals
  (12 * W + 44) * (expressions * gates) + (2 * W + 6) * expressions + 8

/-- The guard is written in polynomial time from the four unary shape parameters. -/
theorem chartBundleBudget_unary {C N G B : List Bool → ℕ}
    (hc : UnaryFn C) (hn : UnaryFn N) (hg : UnaryFn G) (hb : UnaryFn B) :
    UnaryFn (fun x => chartBundleBudget (C x) (N x) (G x) (B x)) := by
  have htotal := hn.mul hg
  have hw := ((hc.add htotal).add hb).add (UnaryFn.const 1)
  have hgate := (((UnaryFn.const 12).mul hw).add (UnaryFn.const 44)).mul htotal
  have houtput := (((UnaryFn.const 2).mul hw).add (UnaryFn.const 6)).mul hn
  exact (hgate.add houtput).add (UnaryFn.const 8)

/-- Gate bounds and bounded rational literals make every suffix fit the same guard. -/
theorem chartBundleRun_compile_bounded {ι : Type*} {n : ℕ} (es : Fin n → RationalWireExpr ι)
    (coordinates gates literals : ℕ) (index : ι → ℕ) (hindex : ∀ i, index i < coordinates)
    (domain : Set (ι → ℝ)) (valid : ∀ i, (es i).Valid domain literals)
    (cost : ∀ i, (es i).gates ≤ gates) :
    let entries := List.ofFn fun i => (es i).compile.chartCode index (es i).compileLiterals
    chartBundleRun coordinates.bits (bitstringListCode entries)
      (List.replicate (chartBundleBudget coordinates n gates literals) true) =
      chartBundleWord (WireBundle.compile es) index (WireBundle.compileLiterals es) := by
  dsimp only
  apply chartBundleRun_compile es coordinates index hindex
  dsimp only
  intro skipped _
  let f (j : Fin (n - skipped)) := es ⟨skipped + j.val, by have := j.isLt; omega⟩
  rw [list_drop_ofFn, chartBundleFold_spec index coordinates hindex, List.length_replicate]
  let p := WireBundle.compile f
  let code := WireBundle.compileLiterals f
  change (chartBundleWord p index code).length ≤ chartBundleBudget coordinates n gates literals
  let width := chartBundleFieldWidth coordinates n gates literals
  have hn : n - skipped ≤ n := Nat.sub_le _ _
  have hg : p.program.size ≤ n * gates := by
    rw [show p.program.size = ∑ i, (f i).gates from WireBundle.compile_size f]
    calc
      _ ≤ ∑ _i : Fin (n - skipped), gates := Finset.sum_le_sum fun i _ => cost _
      _ = (n - skipped) * gates := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hn
  have hsize (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
  have hf : p.program.Valid domain literals := WireBundle.compile_valid f (fun i => valid _)
  have hbound := chartWireTable_length_le
    (⟨p.program, p.output⟩ : LabelledWires ι (Fin (n - skipped))) (Equiv.refl _) index code width
    (fun i => (hsize _).trans ((hindex i).le.trans (by
      dsimp [width, chartBundleFieldWidth]; omega)))
    ((hsize _).trans (hg.trans (by dsimp [width, chartBundleFieldWidth]; omega)))
    (fun i r h => ((code.fits hf i r h).2).trans (by dsimp [width, chartBundleFieldWidth]; omega))
  refine hbound.trans ?_
  change (12 * width + 44) * p.program.size + (2 * width + 6) * (n - skipped) + 8 ≤
    (12 * width + 44) * (n * gates) + (2 * width + 6) * n + 8
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hg) (Nat.mul_le_mul_left
    _ hn)) _

end Sandwich
