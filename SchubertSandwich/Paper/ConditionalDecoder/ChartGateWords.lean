import SchubertSandwich.Paper.ConditionalDecoder.OrderedLabelledWires
import SchubertSandwich.Encodings.BitstringLists

/-! # Encode the indexed wires and rational literals of a chart program -/

noncomputable section

namespace Sandwich

open Complexity Encodings RealAlgebraicSets

/-- Coordinates and earlier arithmetic gates have distinct wire tags. -/
def indexedChartWire {ι : Type*} {g : ℕ} (index : ι → ℕ) : ι ⊕ Fin g → List Bool
  | .inl i => false :: (index i).bits
  | .inr i => true :: i.val.bits

/-- One exact rational constant consists of sign, magnitude, and positive denominator. -/
def chartRationalWord (q : ℚ) : List Bool :=
  decide (q.num < 0) :: pair q.num.natAbs.bits q.den.bits

/-- Number the gate operation and retain its two wire addresses or exact literal. -/
def chartArithmeticGateWord {ι : Type*} {g : ℕ} (index : ι → ℕ) (q : ℚ) :
    ArithmeticGate (ι ⊕ Fin g) → List Bool
  | .constant _ => [false, false, false] ++ chartRationalWord q
  | .add i j => [true, false, false] ++ pair (indexedChartWire index i) (indexedChartWire index j)
  | .sub i j => [false, true, false] ++ pair (indexedChartWire index i) (indexedChartWire index j)
  | .mul i j => [true, true, false] ++ pair (indexedChartWire index i) (indexedChartWire index j)
  | .div i j => [false, false, true] ++ pair (indexedChartWire index i) (indexedChartWire index j)

/-- The arithmetic descriptor has an independently addressed record for each gate. -/
def chartProgramWord {ι : Type*} {p : TargetRationalProgram ι} (index : ι → ℕ)
    (literals : RationalProgramLiterals p) : List Bool :=
  bitstringListCode (List.ofFn fun i => chartArithmeticGateWord index (literals.literal i)
    (p.gate i))

private theorem indexedChartWire_length_bound {ι : Type*} {g width : ℕ} (index : ι → ℕ)
    (hindex : ∀ i, (index i).size ≤ width) (hg : g.size ≤ width) (w : ι ⊕ Fin g) :
    (indexedChartWire index w).length ≤ width + 1 := by
  cases w with
  | inl i =>
    simpa only [indexedChartWire, List.length_cons, Nat.size_eq_bits_len] using
      Nat.add_le_add_right (hindex i) 1
  | inr i =>
    simp only [indexedChartWire, List.length_cons, Nat.size_eq_bits_len]
    exact Nat.add_le_add_right ((Nat.size_le_size i.isLt.le).trans hg) 1

/-- Short labels and bounded rational fields make every gate record short. -/
theorem chartArithmeticGateWord_length_bound {ι : Type*} {g width : ℕ} (index : ι → ℕ)
    (hindex : ∀ i, (index i).size ≤ width) (hg : g.size ≤ width)
    (q : ℚ) (gate : ArithmeticGate (ι ⊕ Fin g))
    (hq : ∀ r, gate = .constant r → q.num.natAbs.size + q.den.size ≤ width) :
    (chartArithmeticGateWord index q gate).length ≤ 3 * width + 9 := by
  have hTwo (a b : ι ⊕ Fin g) :
      (pair (indexedChartWire index a) (indexedChartWire index b)).length ≤ 3 * width + 5 := by
    rw [pair_length]
    have ha := indexedChartWire_length_bound index hindex hg a
    have hb := indexedChartWire_length_bound index hindex hg b
    omega
  cases gate with
  | constant r =>
    have h := hq r rfl
    simp only [chartArithmeticGateWord, chartRationalWord, List.length_append, List.length_cons,
      List.length_nil, pair_length, Nat.size_eq_bits_len]
    omega
  | add a b | sub a b | mul a b | div a b =>
    have h := hTwo a b
    simp only [chartArithmeticGateWord, List.length_append, List.length_cons, List.length_nil]
    omega

end Sandwich

