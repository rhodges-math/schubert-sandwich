import SchubertSandwich.Paper.ConditionalDecoder.ChartBundleWriter

/-! # Compile an indexed code table with a deterministic output labelling -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- The numeric writer builds a bundle from its ordered serialized entries. -/
def orderedBundleWord (coordinates count gates literals : ℕ) (entry : ℕ → List Bool) : List Bool :=
  chartBundleRun coordinates.bits (chartExpressionTable count entry)
    (List.replicate (chartBundleBudget coordinates count gates literals) true)

/-- The bounded ordered compiler preserves polynomial-time entry writers. -/
theorem orderedBundleWord_mem_FP {C N G B : List Bool → ℕ} {E : List Bool → ℕ → List Bool}
    (hc : UnaryFn C) (hn : UnaryFn N) (hg : UnaryFn G) (hb : UnaryFn B)
    (he : (fun x => E (pairFst x) (pairSnd x).length) ∈ FP) :
    (fun x => orderedBundleWord (C x) (N x) (G x) (B x) (E x)) ∈ FP :=
  compileChartExpressionTable_mem_FP hc hn hg hb he

/-- The raw ordered compiler produces precisely the typed program with those labels. -/
theorem orderedBundleWord_spec {ι κ : Type*} {count : ℕ} (order : κ ≃ Fin count)
    (expressions : κ → RationalWireExpr ι) (index : ι → ℕ) (coordinates gates literals : ℕ)
    (hindex : ∀ i, index i < coordinates) (domain : Set (ι → ℝ))
    (hvalid : ∀ l, (expressions l).Valid domain literals) (hcost : ∀ l, (expressions l).gates
      ≤ gates)
    (entry : ℕ → List Bool) (hentry : ∀ i : Fin count,
      entry i.val = (expressions (order.symm i)).compile.chartCode index
        (expressions (order.symm i)).compileLiterals) :
    orderedBundleWord coordinates count gates literals entry =
      chartWireTable (LabelledWires.ofOrderedExpr order expressions) order index
        (LabelledWires.ofOrderedExprLiterals order expressions) := by
  unfold orderedBundleWord
  rw [chartExpressionTable_spec entry _ hentry]
  refine (chartBundleRun_compile_bounded (expressions ∘ order.symm) coordinates gates literals
    index hindex domain (fun i => hvalid (order.symm i)) (fun i => hcost (order.symm i))).trans ?_
  unfold chartBundleWord chartWireTable LabelledWires.ofOrderedExpr
  simp [Function.comp_apply, LabelledWires.ofOrderedExprLiterals]

end Sandwich
