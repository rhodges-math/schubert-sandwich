import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.MatrixGrid
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.GridFromSamples
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.GridWidth

/-! # A determinant coefficient bank for integer multivariate polynomials -/

namespace RelativizedClasses

open Complexity PolynomialSystems Matrix
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Put the low word of every evaluation block into the contiguous sample bank. -/
def polynomialDeterminantSampleRoute (q n wire : ℕ) : AddressedGate :=
  .copy ((wire / 2 ^ q) * (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q n).width
    + wire % 2 ^ q)

/-- Interpolate all radix coefficients from the bank of determinant samples. -/
abbrev polynomialDeterminantSchedule (q n count width : ℕ) : LayerSchedule :=
  (polynomialMatrixDeterminantGrid q n).routeInto (integerGridFromSamples q count width)
    (polynomialDeterminantSampleRoute q n)

private theorem polynomialDeterminantSampleRoute_pack {q n vars : ℕ} (hq : 0 < q)
    (hn : n + 1 ≤ 2 ^ q) (base : ℕ) (hb : 1 < base) (hW : base ^ vars ≤ 2 ^ q)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin vars) ℤ))
    (hA : ∀ i j, (A i j).totalDegree < base) (count width : ℕ) :
    let h := (Nat.le_succ n).trans hn
    let grid := polynomialMatrixDeterminantGrid q n
    (fun wire : Fin (integerGridFromSamples q count width).literalCount =>
      (polynomialDeterminantSampleRoute q n wire.val).eval
        (grid.contents (polynomialMatrixGridInputs (radixMatrixWord h base A)) grid.depth)) =
      integerGridSampleBits (fun i => (radixPolynomial base A.det).eval (i.val : ℤ)) := by
  intro h grid
  funext wire
  obtain ⟨i, bit, hw⟩ := exists_block_address (show Fin (2 ^ q * 2 ^ q) from wire)
  have he : wire = ⟨i.val * 2 ^ q + bit.val, block_address_lt i bit⟩ := Fin.ext hw
  rw [he, integerGridSampleBits_at, polynomialDeterminantSampleRoute,
    block_address_div i bit, block_address_mod i bit, AddressedGate.eval,
    radixMatrixDeterminantGrid_read hq hn base hb hW A hA, radixMatrixSample_det]

/-- When the signed divider can store the interpolation determinants, each
address returns the exact coefficient reduced modulo the word base. -/
theorem polynomialDeterminantSchedule_coeff {q n vars sampleBits : ℕ} (hq : 0 < q)
    (hn : n + 1 ≤ 2 ^ q) (base : ℕ) (hb : 1 < base) (hc : base ^ vars + 1 ≤ 2 ^ q)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin vars) ℤ))
    (hA : ∀ i j, (A i j).totalDegree < base) (hd : A.det.totalDegree < base)
    (hSample : ∀ i : Fin (base ^ vars), |(radixMatrixSample base A (i.val : ℤ)).det|
      ≤ 2 ^ sampleBits)
    (hw : fixedScaleDivisionCapacity (integerGridDeterminantWidth (base ^ vars) sampleBits + 1)
      (integerGridDeterminantWidth (base ^ vars) sampleBits) < 2 ^ q)
    (e : Fin vars →₀ ℕ) (he : ∀ i, e i < base) (bit : Fin (2 ^ q)) :
    let count := base ^ vars
    let width := integerGridDeterminantWidth count sampleBits
    let h := (Nat.le_succ n).trans hn
    let grid := polynomialDeterminantSchedule q n count width
    grid.contents (polynomialMatrixGridInputs (radixMatrixWord h base A)) grid.depth
      (radixExponent base e * (parallelDivisionSchedule q width).width + bit.val) =
        modularBit (A.det.coeff e : Word q) bit := by
  intro count width h grid
  let p := radixPolynomial base A.det
  let slot : Fin count := ⟨radixExponent base e, radixExponent_lt hb e he⟩
  have hW : base ^ vars ≤ 2 ^ q := (Nat.le_succ _).trans hc
  have hs (i : Fin count) : |p.eval (i.val : ℤ)| ≤ (2 : ℤ) ^ sampleBits := by
    rw [← radixMatrixSample_det]
    exact hSample i
  obtain ⟨hDen, hNumer⟩ := integerGridCramer_bound (fun i : Fin count => p.eval (i.val : ℤ)) hs
  have hDegree : p.natDegree < count := natDegree_radixPolynomial_lt base hb _ hd
  change (polynomialDeterminantSchedule q n count width).contents _ _
    (slot.val * (parallelDivisionSchedule q width).width + bit.val) = _
  rw [LayerSchedule.routeInto_contents, polynomialDeterminantSampleRoute_pack hq hn base hb hW A hA]
  rw [integerGridFromSamples_contents hc hw p hDegree hDen hNumer slot bit]
  rw [show p.coeff slot.val = A.det.coeff e from coeff_radixPolynomial base hb _ hd e he]

/-- The sample extraction layer uses a quotient and remainder of the bit address. -/
theorem polynomialDeterminantDirectory {q n count width : List Bool → ℕ}
    (hq : UnaryFn q) (hn : DirectoryNat n) (hc : DirectoryNat count) (hw : DirectoryNat width) :
    LayerDirectory (fun x => polynomialDeterminantSchedule (q x) (n x) (count x) (width x)) := by
  apply (polynomialMatrixDeterminantGridDirectory hq hn).routeInto (integerGridFromSamplesDirectory
    hq hc hw)
  intro shape layer wire hs _ hi
  let N := (DirectoryNat.twoPow hq).comp hs
  let W := (PolynomialSystems.Berkowitz.berkowitzDeterminantDirectory hq hn).width.comp hs
  exact .copy (((hi.div N).mul W).add (hi.mod N))

end RelativizedClasses
