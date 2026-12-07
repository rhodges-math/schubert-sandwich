import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.CoefficientBits
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.DeterminantCircuit

/-! # Routing a polynomial resultant to the determinant coefficient bank -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

/-- A padded coefficient register feeds each matrix entry. The padding beyond
the spatial exponent box uses the remaining identity block. -/
noncomputable def resultantDeterminantRoute (q n base d wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let W := N * N
  let stride := (integerPolynomialGrid q).width
  let order := base ^ n
  let row := wire / stride / N
  let col := wire / stride % N
  let bit := wire % stride
  if bit < W then
    if row < order ∧ col < order then resultantEntryGate n base d W row col bit
    else .constant (decide (row = col ∧ bit = 0))
  else .constant false

private theorem resultantDeterminantRoute_directory {q n base d : List Bool → ℕ}
    (hq : UnaryFn q) (hn : UnaryFn n) (hb : DirectoryNat base) (hd : DirectoryNat d)
    {wire : List Bool → ℕ} (hi : DirectoryNat wire) :
    DirectoryGate (fun x => resultantDeterminantRoute (q x) (n x) (base x) (d x) (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let stride := (integerPolynomialGridDirectory hq).width
  let order := hb.powUnary hn
  let row := (hi.div stride).div N
  let col := (hi.div stride).mod N
  let bit := hi.mod stride
  exact .branch (bit.lt W)
    (.branch ((row.lt order).and (col.lt order))
      (resultantEntryGate_directory hn hb hd W row col bit)
      (.test ((row.eq col).and (bit.eq (.constant 0)))))
    (.constant false)

/-- The determinant uses the same padded matrix order as the spatial bank. -/
noncomputable abbrev resultantDeterminantSchedule (q n base d count width : ℕ) : LayerSchedule :=
  let size := base ^ n
  (bitSource ((n + 1) * size * (2 ^ q * 2 ^ q))).routeInto
    (polynomialDeterminantSchedule q size count width) (resultantDeterminantRoute q n base d)

/-- Direct access to a resultant uses only quotient, remainder and bounded
exponent searches on the short register addresses. -/
theorem resultantDeterminantDirectory {q n base d count width : List Bool → ℕ}
    (hq : UnaryFn q) (hn : UnaryFn n) (hb : DirectoryNat base) (hd : DirectoryNat d)
    (hc : DirectoryNat count) (hw : DirectoryNat width) :
    LayerDirectory (fun x =>
      resultantDeterminantSchedule (q x) (n x) (base x) (d x) (count x) (width x)) := by
  let N := DirectoryNat.twoPow hq
  let size := hb.powUnary hn
  let inputWidth := ((DirectoryNat.ofUnary (hn.add (.const 1))).mul size).mul (N.mul N)
  apply (LayerDirectory.source inputWidth).routeInto (polynomialDeterminantDirectory hq size hc hw)
  intro word layer wire hword _ hwire
  exact resultantDeterminantRoute_directory (hq.comp hword) (hn.comp hword) (hb.comp hword)
    (hd.comp hword) hwire

end RelativizedClasses
