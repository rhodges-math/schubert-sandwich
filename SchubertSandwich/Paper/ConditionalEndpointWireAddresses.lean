import SchubertSandwich.Paper.ConditionalEndpointFormula
import SchubertSandwich.Paper.ConditionalDecoder.SlabOrderedPowers

/-! # Compact wire addresses for the endpoint elimination formula -/

namespace Sandwich

open PolynomialSystems

variable {ι : Type*} {f d : ℕ} (p : TargetRationalProgram ι) (free : ι ≃ Fin f)

/-- The chart's original wires keep their positions. -/
theorem endpointSlabWire_chart (w : TargetSlabWires (d := d) p) :
    (endpointSlabWireOrder p free (.inl w)).val = (slabWireOrder free p w).val := rfl

/-- Free coordinates form the first block. -/
theorem endpointSlabWire_free (j : ι) :
    (endpointSlabWireOrder (d := d) p free (.inl (.inl (.inl j)))).val = (free j).val := rfl

/-- The gate registers follow the chart, normal and slack coordinates. -/
theorem endpointSlabWire_gate (i : Fin p.size) :
    (endpointSlabWireOrder (d := d) p free (.inl (.inr i))).val = f + (d + d) + i.val := by
  rw [endpointSlabWire_chart]
  rfl

/-- The derivative wires occupy the next block, in the free-coordinate order. -/
theorem endpointSlabWire_row (j : ι) :
    (endpointSlabWireOrder (d := d) p free (.inr (.inl j))).val =
      f + (d + d) + p.size + (free j).val := rfl

/-- Each constant wire uses the index of its defining equation, shifted past the chart wires. -/
theorem endpointSlabWire_constant (c : EndpointSlabConstant d) :
    (endpointSlabWireOrder p free (.inr (.inr (.inl c)))).val =
      squaredSlabVars f p.size d + (endpointConstantOrder d c).val := rfl

/-- The constant entries agree with their four-per-coordinate packed order. -/
theorem endpointConstantOrder_values (i : Fin d) :
    (endpointConstantOrder d (.midpoint i)).val = i.val * 4 ∧
    (endpointConstantOrder d (.halfLength i)).val = i.val * 4 + 1 ∧
    (endpointConstantOrder d (.lower i)).val = i.val * 4 + 2 ∧
    (endpointConstantOrder d (.upper i)).val = i.val * 4 + 3 :=
  by simp [endpointConstantOrder, finProdFinEquiv, finSumFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- Tolerance follows all four constant entries of every coordinate. -/
theorem endpointConstantOrder_tolerance :
    (endpointConstantOrder d .tolerance).val = d * 4 := rfl

/-- Normal coordinates follow the free inputs. -/
theorem endpointSlabWire_normal (i : Fin d) :
    (endpointSlabWireOrder p free (.inl (.inl (.inr (.inl i))))).val = f + i.val := rfl

/-- Slack coordinates follow the (d) normal coordinates. -/
theorem endpointSlabWire_slack (i : Fin d) :
    (endpointSlabWireOrder p free (.inl (.inl (.inr (.inr i))))).val = f + (d + i.val) := rfl

/-- Dense storage recognizes a linear monomial by the corresponding radix-three power. -/
theorem endpointDenseMonomial_linear {v slot : ℕ} (fits : slot < 3 ^ v) (i : Fin v) :
    denseMonomial v 3 slot = Finsupp.single i 1 ↔ slot = 3 ^ i.val := by
  rw [qeDenseMonomial_eq_iff fits, ternaryMonomialIndex_linear]
  intro j
  by_cases eq : i = j <;> simp [eq]

/-- A dense address for a quadratic monomial adds the two radix-three powers. -/
theorem endpointDenseMonomial_quadratic {v slot : ℕ} (fits : slot < 3 ^ v) (i j : Fin v) :
    denseMonomial v 3 slot = Finsupp.single i 1 + Finsupp.single j 1 ↔
      slot = 3 ^ i.val + 3 ^ j.val := by
  rw [qeDenseMonomial_eq_iff fits, ternaryMonomialIndex_quadratic]
  intro k
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> decide

end Sandwich
