import SchubertSandwich.Paper.ConditionalDecoder.SlabOrderedMonomialTests
import SchubertSandwich.Paper.ConditionalDecoder.QEShapeStrideWords
import SchubertSandwich.Paper.ConditionalDecoder.ChartGateWords

/-! # Binary monomial comparisons use polynomial-size powers of three -/

namespace Sandwich

open Complexity RelativizedClasses PolynomialSystems

/-- A raw operand's number is local to its coordinate or gate block. -/
def slabWireNumber (coordinates dimension : ℕ) (word : List Bool) : ℕ :=
  let j := Nat.fromBitsLE (word.drop 1)
  if word[0]?.getD false then coordinates + (dimension + dimension) + j else j

/-- The binary number agrees with the order used for symbolic elimination. -/
theorem slabWireNumber_spec {ι : Type*} {f d : ℕ} (free : ι ≃ Fin f)
    (p : TargetRationalProgram ι) (w : ι ⊕ Fin p.size) :
    slabWireNumber f d (indexedChartWire (fun i => (free i).val) w) =
      (slabWireOrder (d := d) free p (Sum.map Sum.inl id w)).val := by
  rcases w with w | j
  · simp [slabWireNumber, indexedChartWire, slabWireOrder, finSumFinEquiv, Nat.fromBitsLE_bits]
  · simp [slabWireNumber, indexedChartWire, slabWireOrder, finSumFinEquiv, Nat.fromBitsLE_bits]

/-- Guard a binary index by the unary number of wires before exponentiating. -/
def slabWirePower (coordinates dimension count : ℕ) (word : List Bool) : ℕ :=
  3 ^ min (slabWireNumber coordinates dimension word) count

/-- In-range wire powers use only a unary loop bounded by the number of published wires. -/
theorem slabWirePower_bits_mem_FP {Coords D Count : List Bool → ℕ} {W : List Bool → List Bool}
    (hc : UnaryFn Coords) (hd : UnaryFn D) (hn : UnaryFn Count) (hw : W ∈ FP) :
    (fun x => (slabWirePower (Coords x) (D x) (Count x) (W x)).bits) ∈ FP := by
  let index x := (W x).drop 1
  have hindex : index ∈ FP := drop_mem_FP hw (UnaryFn.const 1)
  have hbase := hc.add (hd.add hd)
  have hplus := binaryAddressAdd_mem_FP (bits_mem_FP hbase) hindex
  have haddr := FPPred.ite_mem_FP (FPPred.getBit hw (UnaryFn.const 0)) hplus hindex
  have hspec (x : List Bool) :
      Nat.fromBitsLE (if (W x)[0]?.getD false then
        (Nat.fromBitsLE ((Coords x + (D x + D x)).bits) + Nat.fromBitsLE (index x)).bits
        else index x) = slabWireNumber (Coords x) (D x) (W x) := by
    by_cases h : (W x)[0]?.getD false = true <;>
      simp [slabWireNumber, index, Nat.fromBitsLE_bits, h]
  apply unaryPowThree_bits_mem_FP
  exact (UnaryFn.fromBitsLE_min haddr hn).of_eq fun x => by
    rw [hspec]

/-- The sum for a quadratic coefficient can be compared directly with the dense slot address. -/
abbrev slabQuadraticSlot (slot first second : ℕ) : Prop := slot = first + second

/-- Binary addresses suffice even for the product of a wire with itself. -/
theorem slabQuadraticSlot_fpPred {Slot F S : List Bool → List Bool}
    (hslot : Slot ∈ FP) (hf : F ∈ FP) (hs : S ∈ FP) :
    FPPred (fun x => slabQuadraticSlot (Nat.fromBitsLE (Slot x))
      (Nat.fromBitsLE (F x)) (Nat.fromBitsLE (S x))) := by
  have hsum := binaryAddressAdd_mem_FP hf hs
  apply ((binaryAddressLt_fpPred hslot hsum).not.and (binaryAddressLt_fpPred hsum hslot).not).of_iff
  intro x
  simp only [Nat.fromBitsLE_bits, not_lt, slabQuadraticSlot]
  omega

end Sandwich
