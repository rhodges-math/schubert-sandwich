import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.MatrixEvaluation

/-! # Integer determinant samples of a multivariate polynomial matrix -/

namespace RelativizedClasses

open Matrix PolynomialSystems PolynomialSystems.Berkowitz

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The modular determinant bank at any integer grid index agrees with the
integer determinant at that point. -/
theorem radixMatrixDeterminantGrid_read {q n vars : ℕ} (hq : 0 < q) (hn : n + 1 ≤ 2 ^ q)
    (base : ℕ) (hb : 1 < base) (hW : base ^ vars ≤ 2 ^ q)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin vars) ℤ))
    (hA : ∀ i j, (A i j).totalDegree < base) (j bit : Fin (2 ^ q)) :
    let h := (Nat.le_succ n).trans hn
    (polynomialMatrixDeterminantGrid q n).contents (polynomialMatrixGridInputs (radixMatrixWord
      h base A))
      (polynomialMatrixDeterminantGrid q n).depth
      (j.val * (berkowitzDeterminantSchedule q n).width + bit.val) =
      modularBit ((radixMatrixSample base A (j.val : ℤ)).det : Word q) bit := by
  intro h
  rw [polynomialMatrixDeterminantGrid_read hq hn _ (radixMatrixWord_natDegree h base hb hW A hA),
    radixMatrixWord_eval]
  exact (berkowitzDeterminantSchedule_contents
    (integerMatrixWord h (radixMatrixSample base A (j.val : ℤ))) hn bit).symm.trans
    (integerDeterminantSchedule_contents le_rfl hn _ bit)

end RelativizedClasses
