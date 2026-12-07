import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.SymbolicRowFactors

/-! # Exact readout and bounds for symbolic Sturm rows -/

namespace RelativizedClasses

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ
private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

open PolynomialSystems
open scoped Polynomial BigOperators


/-- The routed result is the specified numerator coefficient or common denominator as a full
prefix. -/
theorem sturmRowArithmetic_prefix {q vars sampleBits : ℕ} (hq : 0 < q) (base count : ℕ)
    (t : SturmMatrixTag) (ht : t.order + 1 ≤ 2 ^ q)
    (hb : 1 < base) (heCount : base ^ vars + 1 ≤ 2 ^ q)
    (p r : (Coeff vars)[X]) (hp : p.natDegree < count) (hr : r.natDegree < count)
    (hGrid : SturmGridBounds base t p r sampleBits)
    (hw : fixedScaleDivisionCapacity (integerGridDeterminantWidth (base ^ vars) sampleBits + 1)
      (integerGridDeterminantWidth (base ^ vars) sampleBits) < 2 ^ q)
    (output : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let S := sturmRowArithmetic q t count ec width
    S.contents (sturmDeterminantInputs base count t 0 ec width p r) S.depth
       (output.val * (densePolynomialSumBank q q).width + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base (t.rowValue p r (2 ^ q) output.val)) bit := by
  intro ec width S
  let H : Coeff vars →+* (Word q)[X] :=
    (Polynomial.mapRingHom (Int.castRingHom (Word q))).comp (radixPolynomial base)
  let value := fun o j k => H ((t.rowFactor (2 ^ q) o j k).value t p r o j)
  have run := polynomialProductSums_routedContents
    (source := sturmCramerBank q t count ec width) (factor := sturmRowFactorGate q t count ec width)
    (sturmDeterminantInputs base count t 0 ec width p r) value
    (fun o j k b => sturmRowFactorGate_eval hq base count t ht hb heCount p r hp hr hGrid
      hw o j k b)
    output bit
  rw [run]
  change polynomialPrefixBits (∑ j : Fin (2 ^ q), ∏ k ∈ Finset.range (2 ^ q),
    H ((t.rowFactor (2 ^ q) output.val j.val k).value t p r output.val j.val)) bit =
      polynomialPrefixBits (H (t.rowValue p r (2 ^ q) output.val)) bit
  simp only [← map_prod H, ← map_sum H, SturmMatrixTag.rowValue]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]

end RelativizedClasses

/-! # A uniform sample bound for all tagged Cramer matrices -/

namespace RelativizedClasses

open PolynomialSystems
open scoped Polynomial


/-- Degree and coefficient weight bounds determine the digit width for every replaced column. -/
theorem SturmGridBounds.ofDegreeWeight {vars : ℕ} (base : ℕ) (hb : 1 < base)
    (t : SturmMatrixTag) (p r : (Coeff vars)[X]) (B W : ℕ) (hB : B < base)
    (hDB : t.order * B < base)
    (hp : (mvTotalDegreeMeasure (Fin vars) ℤ).polyCoeffDegree p ≤ B)
    (hr : (mvTotalDegreeMeasure (Fin vars) ℤ).polyCoeffDegree r ≤ B)
    (hpW : ((intMagnitudeMeasure.mvCoefficients (Fin vars)).polyCoefficients).weight p ≤ 2 ^ W)
    (hrW : ((intMagnitudeMeasure.mvCoefficients (Fin vars)).polyCoefficients).weight r ≤ 2 ^ W) :
    SturmGridBounds base t p r (t.order * t.order + W * t.order + (base ^ vars) ^ 2) := by
  constructor
  · intro slot i j
    exact (t.matrix_degree_le (mvTotalDegreeMeasure (Fin vars) ℤ) p r B hp hr slot.val i
      j).trans_lt hB
  · intro slot
    exact (t.det_degree_le (mvTotalDegreeMeasure (Fin vars) ℤ) p r B hp hr slot.val).trans_lt hDB
  · intro slot i
    exact t.sampleAbs_le base hb p r B W slot.val hp hr hDB hpW hrW i

end RelativizedClasses

/-! # Width and depth of the tagged determinant and numerator banks -/

namespace RelativizedClasses

open PolynomialSystems WithinExponent

private theorem sturmInputSize {q count : ℕ} (hc : count ≤ 2 ^ q) :
    WithinExponent (3 * q + 1) ((2 * count) * (2 ^ q * 2 ^ q)) := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  have hTwo : WithinExponent 1 2 := le_rfl
  have h := (hTwo.mul hc).mul (hN.mul hN)
  simpa only [show 1 + q + (q + q) = 3 * q + 1 by omega] using h

/-- The Cramer determinant bank uses at most `1 + 256 * (q + 1)^3` layers. -/
theorem sturmCramerBank_depth_le (q : ℕ) (t : SturmMatrixTag) (count exponentCount width : ℕ) :
    (sturmCramerBank q t count exponentCount width).depth ≤ 1 + 256 * (q + 1) ^ 3 := by
  change 0 + (1 + (polynomialDeterminantSchedule q t.order exponentCount width).depth) ≤ _
  rw [Nat.zero_add]
  exact Nat.add_le_add_left (polynomialDeterminantSchedule_depth_le q t.order exponentCount width) 1

/-- When the order, coefficient count and grid fit, the Cramer bank width fits exponent `11 * q +
7`. -/
theorem sturmCramerBank_width_le {q count exponentCount width : ℕ} (t : SturmMatrixTag)
    (ht : t.order + 1 ≤ 2 ^ q) (hc : count ≤ 2 ^ q) (he : exponentCount + 1 ≤ 2 ^ q) :
    WithinExponent (11 * q + 7) (sturmCramerBank q t count exponentCount width).width := by
  let W := (2 * count) * (2 ^ q * 2 ^ q)
  let D := (polynomialDeterminantSchedule q t.order exponentCount width).width
  change WithinExponent (11 * q + 7) (max W ((t.order + 1) * D + W))
  have hW := sturmInputSize hc
  have hD : WithinExponent (10 * q + 6) D := polynomialDeterminantSchedule_width_le he
  have hT : WithinExponent q (t.order + 1) := ht
  have hBank := hT.mul hD
  exact max_le (hW.mono (by omega)) ((hBank.add hW).mono (by omega))

private theorem sturmAdderWidth (q : ℕ) :
    WithinExponent (3 * q + 4) (densePolynomialLinearOp q false).width := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  have hT : WithinExponent 1 2 := le_rfl
  change WithinExponent (3 * q + 4)
    (max (max (2 * (2 ^ q * 2 ^ q)) (2 ^ q * (carryAdderSchedule q).width)) (2 ^ q * 2 ^ q))
  exact max_le
    (max_le ((hT.mul (hN.mul hN)).mono (by omega))
      ((hN.mul (carryAdder_width_le q)).mono (by omega))) ((hN.mul hN).mono (by omega))

private theorem sturmAdderDepth (q : ℕ) :
    (densePolynomialLinearOp q false).depth = 2 * q + 10 := by
  change 0 + (1 + (carryAdderSchedule q).depth) + (1 + 0) = _
  rw [carryAdder_depth]
  omega

/-- The padded products and sums preserve a single exponential width bound. -/
theorem sturmRowArithmetic_width_le {q count exponentCount width : ℕ} (t : SturmMatrixTag)
    (ht : t.order + 1 ≤ 2 ^ q) (hc : count ≤ 2 ^ q) (he : exponentCount + 1 ≤ 2 ^ q) :
    WithinExponent (11 * q + 7) (sturmRowArithmetic q t count exponentCount width).width := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  change WithinExponent (11 * q + 7) (max
    (max (sturmCramerBank q t count exponentCount width).width
      ((2 ^ q * 2 ^ q) * (2 ^ q * (convolutionSeparated q).width)))
    (2 ^ q * (2 ^ q * (densePolynomialLinearOp q false).width)))
  have hP := (hN.mul hN).mul (hN.mul (convolutionSeparated_width_le q))
  have hS := hN.mul (hN.mul (sturmAdderWidth q))
  exact max_le (max_le (sturmCramerBank_width_le t ht hc he) (hP.mono (by omega)))
    (hS.mono (by omega))

/-- The complete tagged computation has polylogarithmic depth in its register range. -/
theorem sturmRowArithmetic_depth_le (q : ℕ) (t : SturmMatrixTag)
    (count exponentCount width : ℕ) :
    (sturmRowArithmetic q t count exponentCount width).depth ≤ 320 * (q + 1) ^ 3 := by
  change (sturmCramerBank q t count exponentCount width).depth +
    (1 + (0 + q * ((convolutionSeparated q).depth + 1))) +
    (1 + (0 + q * ((densePolynomialLinearOp q false).depth + 1))) ≤ _
  rw [convolutionSeparated_depth, sturmAdderDepth]
  have hD := sturmCramerBank_depth_le q t count exponentCount width
  nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]

end RelativizedClasses

/-! # Individual multivariate coefficients of the routed Sturm rows -/

namespace PolynomialSystems

open scoped Polynomial

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems
open scoped Polynomial


end RelativizedClasses

/-! # Cleared local sign tests as products and sums of tagged row outputs -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial BigOperators

variable {R : Type*} [CommRing R]

/-- One tagged quotient row supplies all coefficients and the scalar needed
for a cleared remainder sign. -/
theorem SymbolicSturmRow.remainder_coefficientSign_rowValue (a b : SymbolicSturmRow R)
    (m n power capacity : ℕ) (hDegrees : n ≤ m) (hOrder : m - n + 1 ≤ capacity)
    (hPower : power < capacity - 1) :
    let t : SturmMatrixTag := ⟨true, m, n, 0⟩
    let p := a.numerator
    let r := b.numerator
    let D := t.rowValue p r capacity (capacity - 1)
    (a.remainder b m n).coefficientSign power =
      (D * p.coeff power - ∑ j ∈ Finset.antidiagonal power,
        t.rowValue p r capacity j.1 * r.coeff j.2) * (a.denominator * D) := by
  intro t p r D
  have hN : 0 < capacity := by omega
  have hD : D = symbolicSturmDivisor r m n := sturmRowValue_denominator t p r capacity hN hOrder
  rw [SymbolicSturmRow.remainder, ite_eq_right (not_lt_of_ge hDegrees),
    SymbolicSturmRow.coefficientSign, hD]
  change (symbolicSturmRemainder p r m n).coeff power * _ = _
  rw [symbolicSturmRemainder, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [sturmRowValue_quotient p r m n 0 capacity j.1 hN]
  have h := Finset.mem_antidiagonal.mp hj
  omega

end PolynomialSystems
