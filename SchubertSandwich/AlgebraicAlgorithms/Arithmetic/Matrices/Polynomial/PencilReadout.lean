import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Polynomial.ProductPencil
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.DeterminantCircuit

/-! # Addressed readout of the Sylvester Gram characteristic coefficient -/

namespace RelativizedClasses

open PolynomialSystems Matrix
open scoped Polynomial

/-- Read the base coefficient at the prescribed characteristic degree from the polynomial
determinant circuit, under its degree, sample-height and division-space bounds. -/
theorem sylvesterGramCoeff_schedule_bit {b q m n sampleBits : ℕ}
    (f g : Polynomial (MvPolynomial (Fin b) ℤ)) (k base : ℕ) (hq : 0 < q)
    (hsize : m + n + 1 ≤ 2 ^ q) (hb : 1 < base)
    (hc : base ^ (b + 1) + 1 ≤ 2 ^ q)
    (e : Fin b →₀ ℕ) (he : ∀ i, e i < base) (hk : k < base) (bit : Fin (2 ^ q)) :
    let S := f.sylvester g m n
    let A := flattenedCharPencil (S.transpose * S)
    let count := base ^ (b + 1)
    let width := integerGridDeterminantWidth count sampleBits
    let circuit := polynomialDeterminantSchedule q (m + n) count width
    (∀ i j, (A i j).totalDegree < base) →
    A.det.totalDegree < base →
    (∀ i : Fin count, |(radixMatrixSample base A (i.val : ℤ)).det| ≤ 2 ^ sampleBits) →
    fixedScaleDivisionCapacity (width + 1) width < 2 ^ q →
    circuit.contents
      (polynomialMatrixGridInputs (radixMatrixWord ((Nat.le_succ _).trans hsize) base A))
      circuit.depth (radixExponent base (e.cons k) * (parallelDivisionSchedule q width).width +
        bit.val) =
      modularBit ((sylvesterGramCoeff f g m n k).coeff e : ZMod (2 ^ (2 ^ q))) bit := by
  intro S A count width circuit hA hdet hs hw
  have hdigit (i : Fin (b + 1)) : (e.cons k) i < base := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Finsupp.cons_zero] using hk
    · simpa only [Finsupp.cons_succ] using he j
  have h := polynomialDeterminantSchedule_coeff hq hsize base hb hc A hA hdet hs hw
    (e.cons k) hdigit bit
  rw [← sylvesterGramCoeff_flattenedPencil f g m n k e] at h
  exact h

end RelativizedClasses
