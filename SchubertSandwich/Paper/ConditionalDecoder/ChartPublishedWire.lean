import SchubertSandwich.Paper.ConditionalDecoder.ChartExpressionWords
import SchubertSandwich.Paper.ConditionalDecoder.SlabOrderedPowers

/-! # Read a published table entry as a coordinate of the next expression bundle -/

namespace Sandwich

open Complexity RelativizedClasses Encodings

/-- A wire already produced by the parent bundle is an input coordinate to a new expression. -/
def chartPublishedWireIndex (coordinates : ℕ) (wire : List Bool) : ℕ :=
  let index := Nat.fromBitsLE (wire.drop 1)
  if wire[0]?.getD false then coordinates + index else index

/-- The reference number agrees with treating old gates as inputs to the next bundle. -/
theorem chartPublishedWireIndex_spec {ι : Type*} {g : ℕ} (coordinates : ℕ) (index : ι → ℕ)
    (wire : ι ⊕ Fin g) :
    chartPublishedWireIndex coordinates (indexedChartWire index wire) =
      chartSegmentCoordinate coordinates index wire := by
  cases wire <;> simp [chartPublishedWireIndex, indexedChartWire, chartSegmentCoordinate,
    Nat.fromBitsLE_bits]

/-- Reading a saved wire uses its tag and one binary addition. -/
theorem chartPublishedWireIndex_bits_mem_FP {C W : List Bool → List Bool}
    (hc : C ∈ FP) (hw : W ∈ FP) :
    (fun x => (chartPublishedWireIndex (Nat.fromBitsLE (C x)) (W x)).bits) ∈ FP := by
  have range := drop_mem_FP hw (UnaryFn.const 1)
  have plus := binaryAddressAdd_mem_FP hc range
  have old := binaryAddressAdd_mem_FP range (constFn_mem_FP [])
  refine mem_FP_of_eq (FPPred.ite_mem_FP (FPPred.getBit hw (UnaryFn.const 0)) plus old) fun x => ?_
  unfold chartPublishedWireIndex
  split
  · rfl
  · change (Nat.fromBitsLE ((W x).drop 1) + 0).bits = _
    rw [Nat.add_zero]

/-- Reading a raw table entry and emitting its variable expression preserves polynomial time. -/
theorem chartSavedExpression_mem_FP {C T : List Bool → List Bool} {I : List Bool → ℕ}
    (hc : C ∈ FP) (ht : T ∈ FP) (hi : UnaryFn I) :
    (fun x => chartVariableWord (chartPublishedWireIndex (Nat.fromBitsLE (C x)) (bitstringListAt
      (T x) (I x)))) ∈ FP := by
  have source := bitstringListAt_mem_FP ht hi
  exact mem_FP_of_eq (chartVariableWord_mem_FP (chartPublishedWireIndex_bits_mem_FP hc source))
    (fun x => by simp only [Nat.fromBitsLE_bits])

end Sandwich
