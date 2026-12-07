import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.ProjectedChart.PortScale
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.HasseReadback
import SchubertSandwich.PolynomialSystems.Elimination.FiniteLiftedSigns

/-! # The contiguous denominator and numerator prefixes of a projected chart -/

namespace PolynomialSystems

open MvPolynomial

/-- The chart receives the projected parameter polynomial and the projections of the retained
partials. -/
noncomputable def projectedChartSource {K : Type*} [CommRing K] {n : ℕ}
    (R : MvPolynomial (Option (Fin n)) K) (direction : ℕ) : Option (Fin n) → Polynomial K
  | none => projectToUnivariate (momentDirection direction) R
  | some i => projectToUnivariate (momentDirection direction) (pderiv (some i) R)

/-- A natural scale is still a constant after flattening and radix substitution. -/
theorem radixPolynomial_flatten_scale_coeff {b : ℕ} (base scale : ℕ)
    (p : Polynomial (MvPolynomial (Fin b) ℤ)) (d : ℕ) :
    (radixPolynomial base (flattenUnivariate b (Polynomial.C (scale : MvPolynomial (Fin b) ℤ)
      * p))).coeff d =
      (radixPolynomial base (flattenUnivariate b p)).coeff d * (scale : ℤ) := by
  let F := (radixPolynomial base).comp (flattenUnivariate b)
  change (F (Polynomial.C (scale : MvPolynomial (Fin b) ℤ) * p)).coeff d =
    (F p).coeff d * (scale : ℤ)
  rw [map_natCast Polynomial.C, map_mul, map_natCast,
    ← map_natCast (Polynomial.C : ℤ →+* Polynomial ℤ), Polynomial.coeff_C_mul, mul_comm]

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The full circuit returns the projected chart in the same contiguous order as the entry bank. -/
abbrev projectedChartPort (q coords count base m width : ℕ) : LayerSchedule :=
  projectedChartScaleSchedule (projectedChartHassePort q coords count base m width) q coords m

/-- The certified operand exponent is monotone in the derivative order. -/
theorem hasseOperandBound_mono_order (base coefficientWidth : ℕ) {i j : ℕ}
    (h : i ≤ j) : hasseOperandBound base i coefficientWidth ≤ hasseOperandBound base j
      coefficientWidth :=
  max_le_max (Nat.mul_le_mul (Nat.size_le_size h) h)
    (Nat.add_le_add_right (Nat.mul_le_mul_left base.size h) coefficientWidth)

/-- The denominator's order also bounds every retained numerator's order. -/
theorem projectedChartOrder_le (m slot : ℕ) : projectedChartOrder m slot ≤ m + 1 := by
  unfold projectedChartOrder
  split <;> omega

private theorem scaledRadixCoeff {b : ℕ} (q base scale : ℕ)
    (p : Polynomial (MvPolynomial (Fin b) ℤ)) (d : ℕ) :
    (radixWordPolynomial (q := q) base
      (flattenUnivariate b (Polynomial.C (scale : MvPolynomial (Fin b) ℤ) * p))).coeff d =
      (radixWordPolynomial (q := q) base (flattenUnivariate b p)).coeff d * (scale : Word q) := by
  simp only [radixWordPolynomial, Polynomial.coeff_map, radixPolynomial_flatten_scale_coeff,
    Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]

/-- The port reads the fixed Hasse order and scale at every coordinate and coefficient position. -/
theorem projectedChartPort_eval_inputs {q b coords base m width coefficientWidth : ℕ}
    (hb : 1 < base) (p : Fin coords → Polynomial (MvPolynomial (Fin b) ℤ))
    (hp : ∀ i, (flattenUnivariate b (p i)).totalDegree < base)
    (hCount : base ^ (b + 1) ≤ 2 ^ q)
    (hCoeff : ∀ i d,
      ((radixPolynomial base (flattenUnivariate b (p i))).coeff d).natAbs ≤ 2 ^ coefficientWidth)
    (hOrder : m + 1 < 2 ^ q)
    (hWidth : hasseOperandBound base (m + 1) coefficientWidth ≤ width)
    (hCapacity : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (slot : Fin coords) (d bit : Fin (2 ^ q)) :
    (projectedChartPort q coords (base ^ (b + 1)) base m width).circuit.eval
      (projectedChartPortInputs fun i => radixWordPolynomial (q := q) base (flattenUnivariate b
        (p i)))
      (projectedChartPortAddress slot d bit) =
    polynomialPrefixBits (radixWordPolynomial (q := q) base
      (flattenUnivariate b (Polynomial.C (projectedChartScale m slot.val : MvPolynomial (Fin b) ℤ) *
        Polynomial.hasseDeriv (projectedChartOrder m slot.val) (p slot))))
      (polynomialPrefixAddress d bit) := by
  let count := base ^ (b + 1)
  let source := projectedChartHassePort q coords count base m width
  let words := fun i => radixWordPolynomial (q := q) base (flattenUnivariate b (p i))
  let values := fun i : Fin coords => radixWordPolynomial (q := q) base
    (flattenUnivariate b (Polynomial.hasseDeriv (projectedChartOrder m i.val) (p i)))
  have hBank (i : Fin coords) (e j : Fin (2 ^ q)) :
      source.contents (projectedChartPortInputs words) source.depth
        (i.val * projectedChartWorkerWidth q + (polynomialPrefixAddress e j).val) =
      modularBit ((values i).coeff e.val) j := by
    have hLe := projectedChartOrder_le m i.val
    refine (projectedChartHassePort_contents (count := count) (base := base) (m := m)
      (width := width) words i (polynomialPrefixAddress e j)).trans ?_
    refine (chartRadixHasseSchedule_eval_flattened hb (p i) (hp i) hCount (hCoeff i)
      (hLe.trans_lt hOrder)
      ((hasseOperandBound_mono_order base coefficientWidth hLe).trans hWidth) hCapacity e
        j).trans ?_
    exact polynomialPrefixBits_at (values i) e j
  refine (projectedChartScaleSchedule_eval (source := source) (m := m)
    (projectedChartPortInputs words) values hBank slot d bit).trans ?_
  rw [polynomialPrefixBits_at, scaledRadixCoeff]

/-- The denominator and numerator scales implement the defining projected-chart formula. -/
theorem projectedChart_eq_portValue {K : Type*} [CommRing K] {n : ℕ}
    (R : MvPolynomial (Option (Fin n)) K) (direction m : ℕ) (i : Option (Fin n)) :
    projectedChart R direction m i =
      Polynomial.C (projectedChartScale m ((liftCoordinateEquiv n i).val) : K) *
        Polynomial.hasseDeriv (projectedChartOrder m ((liftCoordinateEquiv n i).val))
          (projectedChartSource R direction i) := by
  cases i with
  | none => rfl
  | some i =>
    have hi : (liftCoordinateEquiv n (some i)).val ≠ 0 := Nat.succ_ne_zero _
    rw [projectedChartScale, projectedChartOrder, ite_eq_right hi, ite_eq_right hi]
    simp only [Nat.cast_one, Polynomial.C_1, one_mul, projectedChart, projectedChartSource]

/-- The coordinate port has a compact directory independent of the earlier projection routing. -/
theorem projectedChartPort_directory {q coords count base m width : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat coords) (hn : DirectoryNat count)
    (hb : DirectoryNat base) (hm : DirectoryNat m) (hw : DirectoryNat width) :
    LayerDirectory (fun x => projectedChartPort (q x) (coords x) (count x) (base x) (m x)
      (width x)) :=
  projectedChartScaleSchedule_directory (projectedChartHassePort_directory hq hc hn hb hm
    hw) hq hc hm

end RelativizedClasses
