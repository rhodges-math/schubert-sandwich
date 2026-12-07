import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TaylorShiftCorrect

/-! # Evaluate a polynomial at one Gaussian fraction by reading the Taylor constant -/

namespace PolynomialSystems.GaussianScaledPolynomial

open Polynomial
open scoped Polynomial

/-- The first shared-denominator Taylor coefficient is the exact value at its center. -/
theorem taylorCommonDenominator_readZero {p : GaussianScaledPolynomial} (a : GaussianFraction)
    {degree : ℕ} (h : p.numerator.natDegree ≤ degree) :
    ((p.taylorCommonDenominator a degree).readCoeff 0).value = p.value.eval a.value := by
  rw [← coeff_value, value_taylorCommonDenominator a h, Polynomial.taylor_coeff_zero]

end PolynomialSystems.GaussianScaledPolynomial

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Select the constant coefficient's two words and the shared denominator. -/
def taylorAtRecordRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let i := wire % n
  let row := wire / n
  if row = 0 then .copy i
  else if row = 1 then .copy (n * n + i)
  else .copy (gaussianCoefficientCapacity q + i)

/-- The output is a single Gaussian fraction record of the value. -/
abbrev taylorAtRecordSchedule (q degree : ℕ) : LayerSchedule :=
  (taylorShiftSchedule q degree).routeInto (bitSource (3 * 2 ^ q)) (taylorAtRecordRoute q)

/-- Every field of the value record is read exactly modulo the shared arithmetic word. -/
theorem taylorAtRecordSchedule_eval {q degree : ℕ} (hq : 2 ≤ q) (hd : degree < taylorBankHalf q)
    (p : GaussianScaledPolynomial) (a : GaussianFraction) (hp : p.numerator.natDegree ≤ degree)
    (i : Fin (3 * 2 ^ q)) :
    (taylorAtRecordSchedule q degree).circuit.eval (taylorShiftInputs p a) i =
      gaussianFractionRecordBits ((p.taylorCommonDenominator a degree).readCoeff 0) i := by
  let T := taylorShiftSchedule q degree
  let S := taylorAtRecordSchedule q degree
  let g := p.taylorCommonDenominator a degree
  let f := g.numerator.map (gaussianWordReduction q)
  let input := taylorShiftInputs (q := q) p a
  obtain ⟨row, bit, he⟩ := exists_block_address i
  have hi : i = ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩ := Fin.ext he
  have read (j : Fin (gaussianCoefficientCapacity q + 2 ^ q)) :
      T.contents input T.depth j.val = polynomialWithDenominatorBits f g.denominator j :=
    (T.eval_eq_contents input j).symm.trans (taylorShiftSchedule_eval hq hd p a hp j)
  have pick (j : Fin (gaussianCoefficientCapacity q)) :
      T.contents input T.depth j.val = gaussianPolynomialBits f j :=
    (read (j.castLE (Nat.le_add_right _ _))).trans (polynomialWithDenominatorBits_numerator _ _ j)
  have hstart :
      S.circuit.eval input i = (taylorAtRecordRoute q i.val).eval (T.contents input T.depth) := by
    rw [S.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change S.circuit.eval input i = _
  rw [hstart, hi, gaussianFractionRecordBits_at]
  change (taylorAtRecordRoute q (row.val * 2 ^ q + bit.val)).eval (T.contents input T.depth) = _
  simp only [taylorAtRecordRoute, block_address_div row bit, block_address_mod row bit]
  by_cases h0 : row.val = 0
  · rw [ite_eq_left h0, AddressedGate.eval, h0]
    let j : Fin (gaussianCoefficientCapacity q) :=
      ⟨gaussianCoefficientAddress q false 0 bit.val, gaussianCoefficientAddress_lt false (0 : Fin
        (2 ^ q)) bit⟩
    have hj : j.val = bit.val := by simp [j, gaussianCoefficientAddress]
    rw [← hj]
    change T.contents input T.depth j.val = modularBit (↑(g.readCoeff 0).real : Word q) bit
    have hbit := gaussianPolynomialBits_component f false (0 : Fin (2 ^ q)) bit
    change gaussianPolynomialBits f j = _ at hbit
    rw [pick j, hbit, coeff_map, PolynomialSystems.QuadraticComponents.component_false,
      gaussianWordReduction_re]
    rfl
  · rw [ite_eq_right h0]
    by_cases h1 : row.val = 1
    · rw [ite_eq_left h1, AddressedGate.eval, h1]
      let j : Fin (gaussianCoefficientCapacity q) :=
        ⟨gaussianCoefficientAddress q true 0 bit.val, gaussianCoefficientAddress_lt true (0 : Fin
          (2 ^ q)) bit⟩
      have hj : j.val = 2 ^ q * 2 ^ q + bit.val := by simp [j, gaussianCoefficientAddress]
      rw [← hj]
      change T.contents input T.depth j.val = modularBit (↑(g.readCoeff 0).imag : Word q) bit
      have hbit := gaussianPolynomialBits_component f true (0 : Fin (2 ^ q)) bit
      change gaussianPolynomialBits f j = _ at hbit
      rw [pick j, hbit, coeff_map, PolynomialSystems.QuadraticComponents.component_true,
        gaussianWordReduction_im]
      rfl
    · have h2 : row.val = 2 := by have hh := row.isLt; omega
      rw [ite_eq_right h1, AddressedGate.eval, h2]
      let j : Fin (gaussianCoefficientCapacity q + 2 ^ q) :=
        ⟨gaussianCoefficientCapacity q + bit.val, Nat.add_lt_add_left bit.isLt _⟩
      change T.contents input T.depth j.val = modularBit (((g.readCoeff 0).denominator : ℤ)
        : Word q) bit
      rw [Int.cast_natCast]
      exact (read j).trans (polynomialDenominatorBits_read f g.denominator bit)

/-- The Taylor constant readout uses only the three fixed component offsets. -/
theorem taylorAtRecordDirectory {q degree : List Bool → ℕ} (hq : UnaryFn q)
    (hd : DirectoryNat degree) :
    LayerDirectory (fun x => taylorAtRecordSchedule (q x) (degree x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  apply (taylorShiftDirectory hq hd).routeInto (LayerDirectory.source ((c 3).mul n))
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let i := hw.mod w
  let row := hw.div w
  let ws := w.mul w
  exact .branch (row.eq (c 0)) (.copy i)
    (.branch (row.eq (c 1)) (.copy (ws.add i)) (.copy (((c 2).mul ws).add i)))

end RelativizedClasses
