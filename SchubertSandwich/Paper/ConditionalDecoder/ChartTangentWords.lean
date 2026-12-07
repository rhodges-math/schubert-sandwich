import SchubertSandwich.Paper.ConditionalDecoder.ChartPrimitiveWords
import SchubertSandwich.Paper.ConditionalGateTangentExpr

/-! # Emit a tangent expression from a gate tag and the four operand descriptors -/

noncomputable section

namespace Sandwich

open Complexity RealAlgebraicSets LinearProgramming

/-- The compact forward derivative has one short arithmetic template per operation. -/
def chartTangentWord (coordinates : ℕ) (tag a b da db : List Bool) : List Bool :=
  let add := chartBinaryWord coordinates .add
  let sub := chartBinaryWord coordinates .sub
  let mul := chartBinaryWord coordinates .mul
  let div := chartBinaryWord coordinates .div
  if tag = chartBinaryTag .add then add da db
  else if tag = chartBinaryTag .sub then sub da db
  else if tag = chartBinaryTag .mul then add (mul da b) (mul a db)
  else if tag = chartBinaryTag .div then div (sub (mul da b) (mul a db)) (mul b b)
  else chartLiteralWord (chartRationalWord 0)

/-- The tangent template only compares short operation tags and combines four saved operands. -/
theorem chartTangentWord_mem_FP {C T A B DA DB : List Bool → List Bool} (hc : C ∈ FP)
    (ht : T ∈ FP) (ha : A ∈ FP) (hb : B ∈ FP) (hda : DA ∈ FP) (hdb : DB ∈ FP) :
    (fun x => chartTangentWord (Nat.fromBitsLE (C x)) (T x) (A x) (B x) (DA x) (DB x)) ∈ FP := by
  have eq (op : WireBinOp) := FPPred.eqString ht (constFn_mem_FP (chartBinaryTag op))
  have dl := chartBinaryWord_mem_FP .mul hc hda hb
  have dr := chartBinaryWord_mem_FP .mul hc ha hdb
  exact FPPred.ite_mem_FP (eq .add) (chartBinaryWord_mem_FP .add hc hda hdb)
    (FPPred.ite_mem_FP (eq .sub) (chartBinaryWord_mem_FP .sub hc hda hdb)
      (FPPred.ite_mem_FP (eq .mul) (chartBinaryWord_mem_FP .add hc dl dr)
        (FPPred.ite_mem_FP (eq .div)
          (chartBinaryWord_mem_FP .div hc (chartBinaryWord_mem_FP .sub hc dl dr)
            (chartBinaryWord_mem_FP .mul hc hb hb))
          (constFn_mem_FP (chartLiteralWord (chartRationalWord 0))))))

/-- For each recognized tag the writer implements the same symbolic tangent gate. -/
theorem chartTangentWord_binary_spec {ι : Type*} (op : WireBinOp) (coordinates : ℕ)
    (index : ι → ℕ) (hindex : ∀ i, index i < coordinates) (a b da db : RationalWireExpr ι) :
    chartTangentWord coordinates (chartBinaryTag op) (a.chartWord index) (b.chartWord index)
      (da.chartWord index) (db.chartWord index) =
      (gateTangentExpr (op.gate false true) (fun t => if t then b else a)
        (fun t => if t then db else da)).chartWord index := by
  cases op <;> simp [chartTangentWord, chartBinaryTag, WireBinOp.gate, gateTangentExpr,
    chartBinaryWord_eq_expr index coordinates hindex]

/-- A constant gate contributes the exact zero derivative. -/
theorem chartTangentWord_constant_spec {ι : Type*} (coordinates : ℕ) (index : ι → ℕ)
    (a b da db : List Bool) :
    chartTangentWord coordinates [false, false, false] a b da db =
      (RationalWireExpr.literal 0).chartWord index := by
  exact chartLiteralWord_eq_expr 0 index

end Sandwich
