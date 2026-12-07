import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.HasseNumerator
import SchubertSandwich.AlgebraicAlgorithms.Algebra.HasseDerivativeBounds
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.HasseDerivativeNormalization

/-! # Normalize the low-digit chart derivative with one shared factorial -/

namespace RelativizedClasses

open PolynomialSystems Polynomial Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The radix numerator uses the same coefficients before and after taking modular words. -/
theorem chartHasseNumerator_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (p : Polynomial R) (count base order d : ℕ) :
    chartHasseNumerator (p.map f) count base order d = f (chartHasseNumerator p count base
      order d) := by
  unfold chartHasseNumerator
  split
  · rw [coeff_map, map_nsmul]
  · rw [map_zero]

/-- The guarded low digit bounds the falling factorial independently of the tail address. -/
theorem chartHasseNumerator_natAbs_le (p : Polynomial ℤ)
    (count base order coefficientWidth d : ℕ)
    (hp : ∀ j, (p.coeff j).natAbs ≤ 2 ^ coefficientWidth) :
    (chartHasseNumerator p count base order d).natAbs ≤ 2 ^ (hasseOperandBound base order
      coefficientWidth) := by
  unfold chartHasseNumerator
  split
  · rename_i hd
    rw [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    have hb : base ≤ 2 ^ base.size := (Nat.size_le.mp le_rfl).le
    calc
      _ ≤ (d % base + order) ^ order * 2 ^ coefficientWidth :=
        Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) (hp _)
      _ ≤ (2 ^ base.size) ^ order * 2 ^ coefficientWidth :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hd.2.le.trans hb) _)
      _ = 2 ^ (base.size * order + coefficientWidth) := by rw [← Nat.pow_mul, Nat.pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
  · exact Nat.zero_le _

/-- A single factorial word normalizes the dense low-digit derivative. -/
abbrev chartRadixHasseSchedule (q count base order width : ℕ) : LayerSchedule :=
  hasseNormalizationSchedule (chartHasseNumeratorSchedule q count base order) q order width
    AddressedGate.copy

/-- The dense coefficient word is the exact signed quotient of the selected low-digit numerator. -/
theorem chartRadixHasseSchedule_eval {q count base order width : ℕ}
    (p : Polynomial ℤ) (hp : p.natDegree < 2 ^ q) (hOrder : order < 2 ^ q)
    (hCapacity : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (hFactorial : order.factorial ≤ 2 ^ width)
    (hMagnitude : ∀ j : Fin (2 ^ q),
      |((chartHasseNumerator p count base order j.val : ℤ) : ℝ)| ≤ 2 ^ width)
    (d b : Fin (2 ^ q)) :
    (chartRadixHasseSchedule q count base order width).circuit.eval
      (polynomialPrefixBits (p.map (Int.castRingHom (Word q)))) (polynomialPrefixAddress d b) =
      modularBit ((chartHasseNumerator p count base order d.val / (order.factorial : ℤ) : ℤ)
        : Word q) b := by
  let P := chartHasseNumeratorSchedule q count base order
  let f := Int.castRingHom (Word q)
  let pmod := p.map f
  let input := polynomialPrefixBits pmod
  let a := fun i : Fin (2 ^ q) => chartHasseNumerator p count base order i.val
  have hNum (i b : Fin (2 ^ q)) :
      (AddressedGate.copy (polynomialPrefixAddress i b).val).eval (P.contents input P.depth) =
        modularBit (a i : Word q) b := by
    let slot := polynomialPrefixAddress i b
    change P.contents input P.depth slot.val = _
    refine (P.eval_eq_contents input slot).symm.trans ?_
    refine (chartHasseNumeratorSchedule_eval pmod (natDegree_map_le.trans_lt hp)
      count base order hOrder i b).trans ?_
    exact congrArg (fun z : Word q => modularBit z b) (chartHasseNumerator_map f p count
      base order i.val)
  exact hasseNormalizationSchedule_eval (source := P) (numerator := AddressedGate.copy)
    input a hOrder.le hNum hCapacity hFactorial hMagnitude d b

/-- The common operand bound suffices for every radix coefficient address. -/
theorem chartRadixHasseSchedule_eval_of_bounds {q count base order width coefficientWidth : ℕ}
    (p : Polynomial ℤ) (hp : p.natDegree < 2 ^ q)
    (hCoeff : ∀ i, (p.coeff i).natAbs ≤ 2 ^ coefficientWidth)
    (hOrder : order < 2 ^ q) (hWidth : hasseOperandBound base order coefficientWidth ≤ width)
    (hCapacity : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (d b : Fin (2 ^ q)) :
    (chartRadixHasseSchedule q count base order width).circuit.eval
      (polynomialPrefixBits (p.map (Int.castRingHom (Word q)))) (polynomialPrefixAddress d b) =
      modularBit ((chartHasseNumerator p count base order d.val / (order.factorial : ℤ) : ℤ)
        : Word q) b := by
  have hBound : 2 ^ (hasseOperandBound base order coefficientWidth) ≤ 2 ^ width :=
    Nat.pow_le_pow_right (by decide) hWidth
  apply chartRadixHasseSchedule_eval p hp hOrder hCapacity
    ((factorial_le_two_pow_hasseOperandBound base order coefficientWidth).trans hBound)
  intro i
  let v := chartHasseNumerator p count base order i.val
  have hz : v.natAbs ≤ 2 ^ width :=
    (chartHasseNumerator_natAbs_le p count base order coefficientWidth i.val hCoeff).trans hBound
  have hzReal : (v.natAbs : ℝ) ≤ (2 : ℝ) ^ width := by exact_mod_cast hz
  rwa [Nat.cast_natAbs, Int.cast_abs] at hzReal

/-- Sharing the factorial preserves the input and output layout and fixes the exact extra resource
counts. -/
theorem chartRadixHasseSchedule_size (q count base order width : ℕ) :
    let P := chartHasseNumeratorSchedule q count base order
    let F := factorialWordSchedule q order
    let D := parallelDivisionSchedule q width
    let H := chartRadixHasseSchedule q count base order width
    H.literalCount = 2 ^ q * 2 ^ q ∧ H.resultCount = 2 ^ q * 2 ^ q ∧
    H.depth = ((P.depth + (1 + F.depth)) + (1 + D.depth)) + 1 ∧
    H.width = max (max (max P.width (F.width + 2 ^ q * 2 ^ q)) (2 ^ q * D.width))
      (2 ^ q * 2 ^ q) :=
  hasseNormalizationSchedule_size (chartHasseNumeratorSchedule q count base order) q order width
    AddressedGate.copy

/-- The radix mask and the shared normalization compose by a compact directory. -/
theorem chartRadixHasseSchedule_directory {q count base order width : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat count) (hb : DirectoryNat base)
    (ho : DirectoryNat order) (hw : DirectoryNat width) :
    LayerDirectory (fun x => chartRadixHasseSchedule (q x) (count x) (base x) (order x)
      (width x)) :=
  hasseNormalizationSchedule_directory (chartHasseNumeratorSchedule_directory hq hc hb ho)
    hq ho hw (fun _ _ hi => .copy hi)

end RelativizedClasses
