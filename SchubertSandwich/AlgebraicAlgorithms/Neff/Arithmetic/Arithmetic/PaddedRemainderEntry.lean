import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.IdentityPaddedDeterminant
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.Matrix

/-! # Numeric row and column addresses of the padded Sylvester system -/

namespace PolynomialSystems

open Polynomial

/-- The padded matrix uses a contiguous block of coefficients of each input. -/
theorem remainderSylvesterMatrix_pad_entry {K : Type*} [Field K] (P Q : K[X])
    (degree width : ℕ) (h : remainderCoefficientCount P Q degree ≤ width)
    (i j : Fin width) :
    PolynomialSystems.MatrixPadding.identityPad h (remainderSylvesterMatrix P Q degree) i j =
      if i.val < remainderCoefficientCount P Q degree then
        if j.val < remainderCoefficientCount P Q degree then
          if j.val < Q.natDegree - degree then
            if j.val ≤ degree + i.val then P.coeff (degree + i.val - j.val) else 0
          else
            let col := j.val - (Q.natDegree - degree)
            if col ≤ degree + i.val then Q.coeff (degree + i.val - col) else 0
        else 0
      else if j.val < remainderCoefficientCount P Q degree then 0 else if i = j then 1 else 0 := by
  unfold PolynomialSystems.MatrixPadding.identityPad
  by_cases hi : i.val < remainderCoefficientCount P Q degree
  · rw [dite_eq_left hi, ite_eq_left hi]
    by_cases hj : j.val < remainderCoefficientCount P Q degree
    · rw [dite_eq_left hj, ite_eq_left hj]
      by_cases hQ : j.val < Q.natDegree - degree
      · rw [ite_eq_left hQ]
        exact remainderSylvesterMatrix_left P Q degree ⟨i.val, hi⟩ ⟨j.val, hQ⟩
      · rw [ite_eq_right hQ]
        let col : Fin (P.natDegree - degree) := ⟨j.val - (Q.natDegree - degree), by
          unfold remainderCoefficientCount at hj
          omega⟩
        have hcol :
            (⟨j.val, hj⟩ : Fin (remainderCoefficientCount P Q degree)) =
              col.natAdd (Q.natDegree - degree) := by
          apply Fin.ext
          change j.val = Q.natDegree - degree + (j.val - (Q.natDegree - degree))
          omega
        rw [hcol]
        exact remainderSylvesterMatrix_right P Q degree ⟨i.val, hi⟩ col
    · rw [dite_eq_right hj, ite_eq_right hj]
  · rw [dite_eq_right hi, ite_eq_right hi]

end PolynomialSystems
