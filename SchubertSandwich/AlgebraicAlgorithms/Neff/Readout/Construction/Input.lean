import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.InputDirectory
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.DenseInput
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.ShapeWords

/-! # Read the original input into one dense signed modular coefficient prefix -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q
private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Copy each coefficient bit from its signed-input row and zero all rows above the input degree. -/
def neffDensePrefixGate (q degree wire : ℕ) : AddressedGate :=
  let row := wire / 2 ^ q
  if row ≤ degree then .copy (row * (signedInputSchedule q).width + wire % 2 ^ q) else
    .constant false

/-- All padded coefficient rows use the same ordinary word width. -/
abbrev neffDensePrefixSchedule (q degree width : ℕ) : LayerSchedule :=
  (denseCoefficientSchedule q degree width).routeInto (bitSource (Wd q)) (neffDensePrefixGate
    q degree)

/-- Compute the padded coefficient layout using the row quotient, bit remainder, and signed-input
stride. -/
theorem neffDensePrefixSchedule_directory {q degree width : List Bool → ℕ}
    (hq : UnaryFn q) (hd : DirectoryNat degree) (hw : DirectoryNat width) :
    LayerDirectory (fun x => neffDensePrefixSchedule (q x) (degree x) (width x)) := by
  let N := DirectoryNat.twoPow hq
  let hS := denseCoefficientDirectory hq hd hw
  apply hS.routeInto (LayerDirectory.source (N.mul N))
  intro shape layer wire hf _ hi
  let n := N.comp hf
  let row := hi.div n
  let stride := (signedInputDirectory hq).width.comp hf
  exact .branch (row.le (hd.comp hf)) (.copy ((row.mul stride).add (hi.mod n))) (.constant false)

/-- The dense prefix agrees with the input polynomial at all coefficient addresses. -/
theorem neffDensePrefixSchedule_read (data : RootApproximationData) (q : ℕ)
    (hWidth : data.coefficientBits ≤ 2 ^ q) (bit : Fin (Wd q)) :
    let T := neffDensePrefixSchedule q data.degree data.coefficientBits
    T.contents data.packedCoefficientBits T.depth bit.val =
      polynomialPrefixBits (data.integralPolynomial.map (Int.castRingHom (Word q))) bit := by
  intro T
  let S := denseCoefficientSchedule q data.degree data.coefficientBits
  obtain ⟨row, i, hWire⟩ := exists_block_address bit
  have hBit : bit = polynomialPrefixAddress row i := Fin.ext hWire
  have hRoute := congrFun (LayerSchedule.routeInto_contents S (bitSource (Wd q))
    (neffDensePrefixGate q data.degree) data.packedCoefficientBits) bit.val
  change T.contents data.packedCoefficientBits T.depth bit.val = _ at hRoute
  rw [hRoute, bitSource_contents, hBit, polynomialPrefixBits_at, Polynomial.coeff_map]
  change (neffDensePrefixGate q data.degree (row.val * 2 ^ q + i.val)).eval
    (S.contents data.packedCoefficientBits S.depth) = modularBit (data.integralPolynomial.coeff
      row.val : Word q) i
  unfold neffDensePrefixGate
  rw [block_address_div row i, block_address_mod row i]
  by_cases hr : row.val ≤ data.degree
  · let j : Fin (data.degree + 1) := ⟨row.val, Nat.lt_succ_of_le hr⟩
    have hc := congrArg (fun g : Polynomial ℂ => g.coeff j.val) data.integralPolynomial_map
    change (data.integralPolynomial.map (Int.castRingHom ℂ)).coeff j.val = data.polynomial.coeff
      j.val at hc
    rw [Polynomial.coeff_map, Int.coe_castRingHom, data.coeff_polynomial] at hc
    change (data.integralPolynomial.coeff row.val : ℂ) = (data.coefficient j : ℂ) at hc
    have hCoefficient : data.integralPolynomial.coeff row.val = data.coefficient j := by
      exact_mod_cast hc
    rw [ite_eq_left hr, AddressedGate.eval, hCoefficient]
    exact denseCoefficientSchedule_bit data q hWidth j i
  · have hd : data.integralPolynomial.natDegree < row.val := by
      rw [data.integralPolynomial_natDegree]
      omega
    rw [ite_eq_right hr, AddressedGate.eval, coeff_eq_zero_of_natDegree_lt hd]
    simp only [Int.cast_zero, modularBit, ZMod.val_zero, Nat.zero_testBit]

end RelativizedClasses
