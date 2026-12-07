import SchubertSandwich.Paper.ConditionalEndpointWireAddresses
import SchubertSandwich.Paper.ConditionalDecoder.GateCoefficientBits
import SchubertSandwich.Paper.ConditionalDecoder.SlabShortCoefficientWords

/-! # Exact dense coefficient reads for the continued arithmetic gate equations -/

namespace Sandwich

open PolynomialSystems MvPolynomial

variable {ι : Type*} {d f : ℕ} (p : TargetRationalProgram ι) (free : ι ≃ Fin f)

local notation "V" => (squaredSlabVars f p.size d + (d * 4 + 1))

/-- The raw gate reader also works in the enlarged formula with its new constant wires. -/
theorem endpointGateCoefficientWord_spec (literals : RationalProgramLiterals p)
    (i : Fin p.size) {slot : ℕ} (fits : slot < 3 ^ (V + 1)) :
    let gate := chartArithmeticGateWord (fun a => (free a).val) (literals.literal i) (p.gate i)
    let r := slabGateCoefficientWord f d (f + (d + d) + p.size) i.val slot gate
    r = smallShiftWord ((rename ((endpointSlabWireOrder (d := d) p free) ∘ Sum.inl)
      (p.integralEquation literals.literal Sum.inl i)).coeff (denseMonomial (V + 1) 3 slot)) 0 := by
  classical
  let name (w : TargetSlabWires (d := d) p) := endpointSlabWireOrder p free (.inl w)
  let term := denseMonomial (V + 1) 3 slot
  have wireAddress (w : ι ⊕ Fin p.size) :
      slabWirePower f d (f + (d + d) + p.size)
        (indexedChartWire (fun a => (free a).val) w) = 3 ^ (name (Sum.map Sum.inl id w)).val := by
    rw [slabWirePower, slabWireNumber_spec free p w]
    unfold name
    rw [endpointSlabWire_chart, min_eq_left (slabWireOrder (d := d) free p _).isLt.le]
  have linear (j : Fin (V + 1)) :
      linearWireCoefficient term j = (↑(decide (slot = 3 ^ j.val)).toNat : ℤ) := by
    unfold linearWireCoefficient term
    simp only [eq_comm (a := Finsupp.single j 1), endpointDenseMonomial_linear fits]
    split <;> rename_i h <;> simp [h]
  have quadratic (j k : Fin (V + 1)) :
      quadraticWireCoefficient term j k = (↑(decide (slot = 3 ^ j.val + 3 ^ k.val)).toNat : ℤ) := by
    unfold quadraticWireCoefficient term
    simp only [eq_comm (a := Finsupp.single j 1 + Finsupp.single k 1),
      endpointDenseMonomial_quadratic fits]
    split <;> rename_i h <;> simp [h]
  have main := slabGateCoefficientWord_of_tests p free literals i slot name Fin.val term
    wireAddress (eq_comm.trans (qeDenseMonomial_zero_iff _ _ fits)) linear quadratic
  rw [← integralGateCoefficient_spec p name literals.literal Sum.inl i term] at main
  exact main

end Sandwich
