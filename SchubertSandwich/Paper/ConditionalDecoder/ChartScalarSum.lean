import SchubertSandwich.Paper.ConditionalDecoder.ChartBundleWriter
import SchubertSandwich.Paper.ConditionalDecoder.ChartPrimitiveWords

/-! # One bounded accumulator for the scalar terms of a matrix product -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- Sum a list from right to left, using its zero literal as the initial expression. -/
def scalarWireSum {ι : Type*} (terms : List (RationalWireExpr ι)) : RationalWireExpr ι :=
  terms.foldr RationalWireExpr.add (.literal 0)

private theorem scalarWireSum_gates {ι : Type*} (terms : List (RationalWireExpr ι)) (gates : ℕ)
    (cost : ∀ e ∈ terms, e.gates ≤ gates) :
    (scalarWireSum terms).gates ≤ (gates + 1) * terms.length + 1 := by
  induction terms with
  | nil => simp [scalarWireSum, RationalWireExpr.gates]
  | cons e es ih =>
    have he := cost e List.mem_cons_self
    have hes := ih (fun x hx => cost x (List.mem_cons_of_mem _ hx))
    simp only [scalarWireSum, List.foldr_cons, RationalWireExpr.gates, List.length_cons,
      Nat.mul_add, Nat.mul_one] at hes ⊢
    omega

private theorem scalarWireSum_valid {ι : Type*} (terms : List (RationalWireExpr ι))
    (domain : Set (ι → ℝ)) (fit : ∀ e ∈ terms, e.Valid domain 4) :
    (scalarWireSum terms).Valid domain 4 := by
  induction terms with
  | nil =>
    change (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size ≤ 4
    decide
  | cons e es ih =>
    exact ⟨fit _ List.mem_cons_self, ih (fun x hx => fit _ (List.mem_cons_of_mem _ hx))⟩

private theorem scalarWord_length_le {ι : Type*} (e : RationalWireExpr ι) (coordinates M : ℕ)
    (index : ι → ℕ) (hindex : ∀ i, index i < coordinates) (domain : Set (ι → ℝ))
    (fit : e.Valid domain 4) (cost : e.gates ≤ M) :
    (e.chartWord index).length ≤ chartBundleBudget coordinates 1 M 4 := by
  let p := e.compile
  let code := e.compileLiterals
  let w := chartBundleFieldWidth coordinates 1 M 4
  let labelled : LabelledWires ι (Fin 1) := ⟨p.program, fun _ => p.output⟩
  have hsize (t : ℕ) : t.size ≤ t := Nat.size_le.mpr Nat.lt_two_pow_self
  have hgates : p.program.size ≤ M := e.compile_size.trans_le cost
  have hw₁ (i : ι) : (index i).size ≤ w := (hsize _).trans
    ((hindex i).le.trans (by dsimp [w, chartBundleFieldWidth]; omega))
  have hw₂ : p.program.size.size ≤ w := (hsize _).trans
    (hgates.trans (by dsimp [w, chartBundleFieldWidth]; omega))
  have hw₃ := code.fits (e.compile_valid fit)
  have hlabel := chartWireTable_length_le labelled (Equiv.refl _) index code w hw₁ hw₂
    (fun i r h => (hw₃ i r h).2.trans (by dsimp [w, chartBundleFieldWidth]; omega))
  have hsmall : (e.chartWord index).length ≤
      (chartWireTable labelled (Equiv.refl _) index code).length := by
    unfold RationalWireExpr.chartWord CompiledWire.chartCode chartWireTable
    simp only [pair_length, List.ofFn_succ, List.ofFn_zero]
    simp [bitstringListCode, bitstringListBody, pair_length, labelled, p, code]
    omega
  refine hsmall.trans (hlabel.trans ?_)
  change (12 * w + 44) * p.program.size + (2 * w + 6) * 1 + 8 ≤
    (12 * w + 44) * (1 * M) + (2 * w + 6) * 1 + 8
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by
    simpa using hgates)) _) _

private theorem scalarWireSum_foldCode {ι : Type*} (terms : List (RationalWireExpr ι))
    (coordinates : ℕ) (index : ι → ℕ) (hindex : ∀ i, index i < coordinates) :
    (terms.map (fun e => e.chartWord index)).foldr (fun a b => chartBinaryWord coordinates .add a b)
      (chartLiteralWord (chartRationalWord 0)) = (scalarWireSum terms).chartWord index := by
  induction terms with
  | nil => exact chartLiteralWord_eq_expr 0 index
  | cons e es ih =>
    simp only [List.map_cons, List.foldr_cons, ih, scalarWireSum]
    exact chartBinaryWord_eq_expr index coordinates hindex .add e (scalarWireSum es)

/-- The packed right-to-left sum never needs more than one bounded partial expression. -/
theorem chartScalarSum_code {ι : Type*} (terms : List (RationalWireExpr ι)) (coordinates gates : ℕ)
    (index : ι → ℕ) (hindex : ∀ i, index i < coordinates)
    (domain : Set (ι → ℝ)) (fit : ∀ e ∈ terms, e.Valid domain 4) (cost : ∀ e ∈ terms,
      e.gates ≤ gates) :
    chartTableRun (fun c => chartBinaryWord c .add) (chartLiteralWord (chartRationalWord 0))
      coordinates.bits (bitstringListCode (terms.map fun e => e.chartWord index))
      (List.replicate (chartBundleBudget coordinates 1 ((gates + 1) * terms.length + 1) 4) true) =
      (scalarWireSum terms).chartWord index := by
  rw [chartTableRun_eq_foldr, scalarWireSum_foldCode terms coordinates index hindex]
  intro skipped _
  rw [← List.map_drop, scalarWireSum_foldCode _ coordinates index hindex, List.length_replicate]
  apply scalarWord_length_le _ _ _ index hindex domain
  · exact scalarWireSum_valid _ domain fun e he => fit e (List.mem_of_mem_drop he)
  · refine (scalarWireSum_gates _ gates (fun e he => cost e (List.mem_of_mem_drop he))).trans ?_
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by simp [List.length_drop])) _

/-- The summing accumulator uses the polynomial-time chart arithmetic operation. -/
theorem chartScalarSum_mem_FP {C T B : List Bool → List Bool} (hc : C ∈ FP) (ht : T ∈ FP)
    (hb : B ∈ FP) :
    (fun x => chartTableRun (fun c => chartBinaryWord c .add) (chartLiteralWord
      (chartRationalWord 0))
      (C x) (T x) (B x)) ∈ FP := by
  apply chartTableRun_mem_FP (fun c => chartBinaryWord c .add) (chartLiteralWord
    (chartRationalWord 0))
    (hc := hc) (ht := ht) (hb := hb)
  intro A L R hA hL hR
  exact chartBinaryWord_mem_FP .add hA hL hR

end Sandwich
