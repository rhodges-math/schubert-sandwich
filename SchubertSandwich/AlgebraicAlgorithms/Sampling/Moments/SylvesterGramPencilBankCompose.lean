import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.SylvesterGramPencilBankGrid
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Polynomial.ProductInt
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Polynomial.PencilReadout

/-! # From the two Sylvester factors to the Gram characteristic coefficient -/

namespace RelativizedClasses

open PolynomialSystems Complexity
open scoped Matrix Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Place the transpose and the original matrix in the two input squares. -/
noncomputable abbrev gramRadixProductBits {b n : ℕ} (q base : ℕ)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ)) :
    Fin (polynomialMatrixProductSource q).literalCount → Bool :=
  polynomialMatrixProductBits (reducePolynomialMatrix q (A.transpose.map (radixPolynomial base)))
    (reducePolynomialMatrix q (A.map (radixPolynomial base)))

/-- Product entries are the modular radix coefficients of the Gram matrix. -/
theorem gramRadixProduct_contents {q b n : ℕ} (base : ℕ)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ))
    (hq : 0 < q) (fit : n * n ≤ 2 ^ q) (hn : n ≤ 2 ^ q)
    (i j : Fin n) (degree bit : Fin (2 ^ q)) :
    let S := polynomialMatrixProductSchedule q n n n
    S.contents (gramRadixProductBits q base A) S.depth
      ((i.val * n + j.val) * (densePolynomialSumBank q q).width +
        (degree.val * 2 ^ q + bit.val)) =
      modularBit ((radixPolynomial base ((A.transpose * A) i j)).coeff degree.val : Word q)
        bit := by
  let φ : MvPolynomial (Fin b) ℤ →+* Polynomial ℤ := radixPolynomial base
  have hm : A.transpose.map φ * A.map φ = (A.transpose * A).map φ :=
    (Matrix.map_mul (L := A.transpose) (M := A) (f := φ)).symm
  simpa only [gramRadixProductBits, polynomialPrefixAddress, hm, Matrix.map_apply] using
    polynomialMatrixProduct_intCoeff (A.transpose.map φ) (A.map φ) hq fit hn i j degree bit

/-- Multiply the row-major factors, subtract from the diagonal variable, and evaluate
the resulting determinant schedule. -/
abbrev sylvesterGramPencilSchedule (q size base count width : ℕ) : LayerSchedule :=
  gramPencilDeterminant (polynomialMatrixProductSchedule q size size size) q size base count width 0
    (densePolynomialSumBank q q).width

/-- The addresses of the full product, pencil subtraction and determinant are
computed from compact shape data. -/
theorem sylvesterGramPencilDirectory {q size base count width : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) (hb : DirectoryNat base)
    (hc : DirectoryNat count) (hw : DirectoryNat width) :
    LayerDirectory (fun x =>
      sylvesterGramPencilSchedule (q x) (size x) (base x) (count x) (width x)) :=
  (gramPencilBankDirectory (polynomialMatrixProductDirectory hq hs hs hs) hq hs hb
      (.constant 0) (densePolynomialSumBankDirectory hq hq).width).routeInto
    (polynomialDeterminantDirectory hq hs hc hw) (gramPencilGridRouteDirectory hq hs)

/-- The physical product and pencil bank return the exact base coefficient of the
Sylvester Gram rank test at the chosen address. -/
theorem sylvesterGramPencilSchedule_coeff {q b m n sampleBits : ℕ}
    (f g : Polynomial (MvPolynomial (Fin b) ℤ)) (k base : ℕ) (hq : 0 < q)
    (fit : (m + n) * (m + n) ≤ 2 ^ q) (hs : m + n + 1 ≤ 2 ^ q)
    (hb : 1 < base) (hc : base ^ (b + 1) + 1 ≤ 2 ^ q)
    (e : Fin b →₀ ℕ) (he : ∀ i, e i < base) (hk : k < base) (bit : Fin (2 ^ q)) :
    let A := f.sylvester g m n
    let pencil := flattenedCharPencil (A.transpose * A)
    let count := base ^ (b + 1)
    let width := integerGridDeterminantWidth count sampleBits
    let S := sylvesterGramPencilSchedule q (m + n) base count width
    (∀ i j, (pencil i j).totalDegree < base) →
    pencil.det.totalDegree < base →
    (∀ i : Fin count, |(radixMatrixSample base pencil (i.val : ℤ)).det| ≤ 2 ^ sampleBits) →
    fixedScaleDivisionCapacity (width + 1) width < 2 ^ q →
    S.contents (gramRadixProductBits q base A) S.depth
      (radixExponent base (e.cons k) * (parallelDivisionSchedule q width).width + bit.val) =
      modularBit ((sylvesterGramCoeff f g m n k).coeff e : Word q) bit := by
  intro A pencil count width S hA hdet hsample hwidth
  let stride := (densePolynomialSumBank q q).width
  let P := polynomialMatrixProductSchedule q (m + n) (m + n) (m + n)
  have hn : m + n ≤ 2 ^ q := (Nat.le_succ _).trans hs
  have hRead := gramRadixProduct_contents base A hq fit hn
  have hOut := gramPencilDeterminant_contents (source := P) (A.transpose * A)
    (Nat.zero_lt_of_lt hb) fit hn (gramRadixProductBits q base A) count width 0 stride (by
      intro i j degree bit
      simpa only [Nat.zero_add, stride, P] using hRead i j degree bit)
  let U := gramPencilDeterminant P q (m + n) base count width 0 stride
  change U.contents (gramRadixProductBits q base A) U.depth _ = _
  rw [hOut]
  exact sylvesterGramCoeff_schedule_bit f g k base hq hs hb hc e he hk bit hA hdet hsample hwidth

end RelativizedClasses
