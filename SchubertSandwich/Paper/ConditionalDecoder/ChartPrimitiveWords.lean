import SchubertSandwich.Paper.ConditionalDecoder.ChartExpressionWords
import SchubertSandwich.Paper.ConditionalRationalChartPrimitives

/-! # The compact producers for the rational chart's local expressions -/

noncomputable section

namespace Sandwich

open Complexity

/-- Serialize the compiled gate table of a local expression. -/
def RationalWireExpr.chartWord {ι : Type*} (e : RationalWireExpr ι) (index : ι → ℕ) : List Bool :=
  e.compile.chartCode index e.compileLiterals

/-- A local reference is serialized at its given coordinate. -/
theorem chartVariableWord_eq_expr {ι : Type*} (i : ι) (index : ι → ℕ) :
    chartVariableWord (index i) = (RationalWireExpr.wire i).chartWord index :=
  chartVariableWord_spec index i

/-- A local rational literal contributes precisely one constant descriptor. -/
theorem chartLiteralWord_eq_expr {ι : Type*} (q : ℚ) (index : ι → ℕ) :
    chartLiteralWord (chartRationalWord q) = (RationalWireExpr.literal q).chartWord index :=
  chartLiteralWord_spec index q

/-- A binary expression is emitted by the same operation tag at the last shared gate. -/
theorem chartBinaryWord_eq_expr {ι : Type*} (index : ι → ℕ) (coords : ℕ) (h : ∀ i, index i < coords)
    (op : WireBinOp) (a b : RationalWireExpr ι) :
    chartBinaryWord coords op (a.chartWord index) (b.chartWord index) =
      (match op with
       | .add => RationalWireExpr.add a b
       | .sub => RationalWireExpr.sub a b
       | .mul => RationalWireExpr.mul a b
       | .div => RationalWireExpr.div a b).chartWord index := by
  cases op <;> exact chartBinaryWord_spec index coords h _ a.compile b.compile a.compileLiterals
    b.compileLiterals

/-- The product-chart radial factors use a shared short expression schema. -/
def radialFactorWords (coords : ℕ) (wire : List Bool) : List Bool × List Bool :=
  let sq := chartBinaryWord coords .mul wire wire
  let one := chartLiteralWord (chartRationalWord 1)
  let twice := chartBinaryWord coords .mul (chartLiteralWord (chartRationalWord 2)) wire
  let den := chartBinaryWord coords .add one sq
  (chartBinaryWord coords .div (chartBinaryWord coords .sub one sq) den,
    chartBinaryWord coords .div twice den)

/-- The local radial template writes two short programs in polynomial time. -/
theorem radialFactorWords_mem_FP {C X : List Bool → List Bool} (hc : C ∈ FP) (hx : X ∈ FP) :
    ((fun x => (radialFactorWords (Nat.fromBitsLE (C x)) (X x)).1) ∈ FP) ∧
      ((fun x => (radialFactorWords (Nat.fromBitsLE (C x)) (X x)).2) ∈ FP) := by
  have one := constFn_mem_FP (chartLiteralWord (chartRationalWord 1))
  have two := constFn_mem_FP (chartLiteralWord (chartRationalWord 2))
  have sq := chartBinaryWord_mem_FP .mul hc hx hx
  have den := chartBinaryWord_mem_FP .add hc one sq
  have a := chartBinaryWord_mem_FP .sub hc one sq
  have b := chartBinaryWord_mem_FP .mul hc two hx
  exact ⟨chartBinaryWord_mem_FP .div hc a den, chartBinaryWord_mem_FP .div hc b den⟩

/-- The radial writers implement exactly the two symbolic radial expressions. -/
theorem radialFactorWords_spec {ι : Type*} (index : ι → ℕ) (coords : ℕ) (h : ∀ i, index i <
    coords) (a : ι) :
    radialFactorWords coords (chartVariableWord (index a)) =
      ((radialWireExpr a).1.chartWord index, (radialWireExpr a).2.chartWord index) := by
  simp [radialFactorWords, radialWireExpr, chartVariableWord_eq_expr a index,
    chartLiteralWord_eq_expr 1 index, chartLiteralWord_eq_expr 2 index, chartBinaryWord_eq_expr
      index coords h]

/-- The phase multiplies the two radial expressions by its semicircle sign. -/
def phaseFactorWords (coords : ℕ) (negative : Bool) (wire : List Bool) : List Bool × List Bool :=
  let a := radialFactorWords coords wire
  let s := chartLiteralWord (chartRationalWord (if negative then -1 else 1))
  (chartBinaryWord coords .mul s a.1, chartBinaryWord coords .mul s a.2)

/-- Selecting the sign and adding it to each phase expression preserves polynomial time. -/
theorem phaseFactorWords_mem_FP {C X : List Bool → List Bool} (hc : C ∈ FP) (hx : X ∈ FP)
    {negative : List Bool → Prop} [DecidablePred negative] (hs : FPPred negative) :
    ((fun x => (phaseFactorWords (Nat.fromBitsLE (C x)) (decide (negative x)) (X x)).1) ∈ FP) ∧
      ((fun x => (phaseFactorWords (Nat.fromBitsLE (C x)) (decide (negative x)) (X x)).2) ∈
        FP) := by
  obtain ⟨hA, hB⟩ := radialFactorWords_mem_FP hc hx
  have hsign : (fun x => chartLiteralWord (chartRationalWord (if decide (negative x) then -1
    else 1))) ∈ FP := by
    refine mem_FP_of_eq (FPPred.ite_mem_FP hs
      (constFn_mem_FP (chartLiteralWord (chartRationalWord (-1))))
      (constFn_mem_FP (chartLiteralWord (chartRationalWord 1)))) fun x => ?_
    by_cases h : negative x <;> simp [h]
  exact ⟨chartBinaryWord_mem_FP .mul hc hsign hA, chartBinaryWord_mem_FP .mul hc hsign hB⟩

/-- The closed chart's phase writer uses the paper's rational semicircle formula. -/
theorem phaseFactorWords_spec {ι : Type*} (index : ι → ℕ) (coords : ℕ) (h : ∀ i, index i < coords)
    (negative : Bool) (a : ι) :
    phaseFactorWords coords negative (chartVariableWord (index a)) =
      ((phaseWireExpr negative a).1.chartWord index, (phaseWireExpr negative a).2.chartWord
        index) := by
  unfold phaseFactorWords
  rw [radialFactorWords_spec index coords h a]
  simp [phaseWireExpr, radialWireExpr, chartLiteralWord_eq_expr (if negative then -1 else 1) index,
    chartBinaryWord_eq_expr index coords h]

end Sandwich
