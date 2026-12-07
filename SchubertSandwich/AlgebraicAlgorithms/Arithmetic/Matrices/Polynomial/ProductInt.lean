import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Polynomial.ProductCorrect

/-! # Reduction of integer polynomial matrix coefficients to modular words -/

namespace RelativizedClasses

open scoped Polynomial Matrix

/-- Reduce the coefficients in each entry independently. -/
noncomputable abbrev reducePolynomialMatrix {rows columns : ℕ} (q : ℕ)
    (A : Matrix (Fin rows) (Fin columns) ℤ[X]) :
    Matrix (Fin rows) (Fin columns) ((ZMod (2 ^ (2 ^ q)))[X]) :=
  A.map (Polynomial.mapRingHom (Int.castRingHom (ZMod (2 ^ (2 ^ q)))))

/-- The matrix-product circuit returns the modular reduction of the exact integer coefficient. -/
theorem polynomialMatrixProduct_intCoeff {q rows middle columns : ℕ}
    (A : Matrix (Fin rows) (Fin middle) ℤ[X]) (B : Matrix (Fin middle) (Fin columns) ℤ[X])
    (hq : 0 < q) (hshape : rows * columns ≤ 2 ^ q) (hmiddle : middle ≤ 2 ^ q)
    (i : Fin rows) (j : Fin columns) (degree bit : Fin (2 ^ q)) :
    let S := polynomialMatrixProductSchedule q rows middle columns
    S.contents (polynomialMatrixProductBits (reducePolynomialMatrix q A)
      (reducePolynomialMatrix q B)) S.depth
      ((i.val * columns + j.val) * (densePolynomialSumBank q q).width +
        (polynomialPrefixAddress degree bit).val) =
      modularBit (((A * B) i j).coeff degree.val : ZMod (2 ^ (2 ^ q))) bit := by
  intro S
  rw [polynomialMatrixProduct_contents _ _ hq hshape hmiddle, polynomialPrefixBits_at]
  let coefficientMap := Polynomial.mapRingHom (Int.castRingHom (ZMod (2 ^ (2 ^ q))))
  rw [show reducePolynomialMatrix q A * reducePolynomialMatrix q B =
      reducePolynomialMatrix q (A * B) from
        (Matrix.map_mul (L := A) (M := B) (f := coefficientMap)).symm]
  simp only [reducePolynomialMatrix, Matrix.map_apply,
    Polynomial.coe_mapRingHom, Polynomial.coeff_map, Int.coe_castRingHom]

end RelativizedClasses
