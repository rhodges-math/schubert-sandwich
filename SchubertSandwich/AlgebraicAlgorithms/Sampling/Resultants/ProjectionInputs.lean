import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.RetainedResultantPartial
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.DerivativeIdentity
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.ProjectedChart.Port

/-! # The denominator and numerator inputs to the projected chart -/

namespace PolynomialSystems

open MvPolynomial

variable {n b : ℕ}

/-- The raw resultant, with one partial taken for a retained numerator slot. -/
noncomputable def resultantProjectionOperand
    (P : MvPolynomial (Option (Fin (n + 1))) (Polynomial (Polynomial (MvPolynomial (Fin b) ℤ))))
    (slot : Option (Fin n)) :=
  slot.elim P (fun j => pderiv (retainedResultantCoordinate (some j)) P)

/-- Each retained resultant coordinate has flat index two plus its coordinate index. -/
theorem flatRetainedResultantCoordinate_val (b : ℕ) (j : Fin n) :
    (flatRetainedResultantCoordinate b (some j)).val = j.val + 2 := rfl

/-- The readouts of the chosen partial give the corresponding projected chart argument. -/
theorem projectedChartSource_eq_resultant
    (P : MvPolynomial (Option (Fin (n + 1))) (Polynomial (Polynomial (MvPolynomial (Fin b) ℤ))))
    (outer inner lift direction : ℕ) (slot : Option (Fin n)) :
    projectToUnivariate (momentDirection direction)
      (dropLiftCoefficient (nestedCoefficient (resultantProjectionOperand P slot) outer
        inner) lift) =
    projectedChartSource (dropLiftCoefficient (nestedCoefficient P outer inner) lift) direction
      slot := by
  cases slot with
  | none => rfl
  | some j =>
    change projectToUnivariate (momentDirection direction)
      (dropLiftCoefficient (nestedCoefficient (pderiv (retainedResultantCoordinate (some j)) P)
        outer inner) lift) = _
    rw [nestedCoefficient_pderiv, dropLiftCoefficient_pderiv]
    rfl

/-- Selecting the polynomial or a retained-coordinate partial derivative does not increase the
flattened total degree. -/
theorem resultantProjectionInput_degree
    (P : MvPolynomial (Option (Fin (n + 1))) (Polynomial (Polynomial (MvPolynomial (Fin b) ℤ))))
    (slot : Option (Fin n)) :
    (flattenResultant (n + 1) b (resultantProjectionOperand P slot)).totalDegree ≤
      (flattenResultant (n + 1) b P).totalDegree := by
  cases slot with
  | none => rfl
  | some j =>
    change (flattenResultant (n + 1) b (pderiv (retainedResultantCoordinate (some j))
      P)).totalDegree ≤ _
    rw [flattenResultant_retainedPartial]
    exact (totalDegree_pderiv_le_pred _ _ le_rfl).trans (Nat.sub_le _ _)

/-- Taking a retained-coordinate partial derivative does not increase the degree of the nested
coefficient after fixing the lift exponent. -/
theorem resultantProjectionInput_readout_degree
    (P : MvPolynomial (Option (Fin (n + 1))) (Polynomial (Polynomial (MvPolynomial (Fin b) ℤ))))
    (outer inner lift : ℕ) (slot : Option (Fin n)) :
    (dropLiftCoefficient (nestedCoefficient (resultantProjectionOperand P slot) outer inner)
      lift).totalDegree ≤
      (dropLiftCoefficient (nestedCoefficient P outer inner) lift).totalDegree := by
  cases slot with
  | none => rfl
  | some j =>
    change (dropLiftCoefficient (nestedCoefficient (pderiv (retainedResultantCoordinate (some j)) P)
      outer inner) lift).totalDegree ≤ _
    rw [nestedCoefficient_pderiv, dropLiftCoefficient_pderiv]
    exact (totalDegree_pderiv_le_pred _ _ le_rfl).trans (Nat.sub_le _ _)

end PolynomialSystems
