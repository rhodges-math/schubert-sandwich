import SchubertSandwich.SchubertIntersections.IncidenceDimension
import SchubertSandwich.SchubertIntersections.CellIncidenceCoordinates
import SchubertSandwich.SchubertIntersections.ForMathlib.MatrixMapInverse
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Polynomial extension of the cell incidence projection

The normalized cell matrices are invertible over every coefficient ring.
Consequently the two incidence parameters are polynomial in all affine cell
and upper-entry coordinates, even when the upper factors are singular. On
the invertible upper-coordinate open they are the incidence projection.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

/-- The scalar entries of a pair of square matrices. -/
abbrev MatrixPairIndex (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)

/-- Read the entries of two matrices in first-factor, second-factor order. -/
def matrixPairEntries {R : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) : MatrixPairIndex n → R :=
  Sum.elim (fun p => M.1 p.1 p.2) (fun p => M.2 p.1 p.2)

/-- Extend the cell/Borel projection to every affine upper-entry coordinate. -/
def affineCellIncidenceParameters {R : Type*} [CommRing R] {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) (a : CellIncidenceIndex u v w → R) :
    Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R :=
  (cellMatrix u (fun p => a (.inl p)) *
    upperMatrixLinear R n (fun p => a (.inr (.inr (.inr (.inl p))))) *
      (cellMatrix v (fun p => a (.inr (.inl p))))⁻¹,
    cellMatrix u (fun p => a (.inl p)) *
    upperMatrixLinear R n (fun p => a (.inr (.inr (.inr (.inr p))))) *
      (cellMatrix w (fun p => a (.inr (.inr (.inl p)))))⁻¹)

/-- The affine parameter formula commutes with every coefficient ring homomorphism. -/
theorem map_affineCellIncidenceParameters {R S : Type*} [CommRing R] [CommRing S]
    {n : ℕ} (u v w : Equiv.Perm (Fin n)) (a : CellIncidenceIndex u v w → R)
    (f : R →+* S) :
    ((affineCellIncidenceParameters u v w a).1.map f,
      (affineCellIncidenceParameters u v w a).2.map f) =
      affineCellIncidenceParameters u v w (fun p => f (a p)) := by
  unfold affineCellIncidenceParameters
  simp only [Matrix.map_mul (f := f), map_cellMatrix, map_upperMatrixLinear]
  rw [Matrix.map_nonsing_inv_of_isUnit_det f _ (cellMatrix_isUnit_det v _),
    Matrix.map_nonsing_inv_of_isUnit_det f _ (cellMatrix_isUnit_det w _),
    map_cellMatrix, map_cellMatrix]

/-- List the scalar entries of an cell/Borel coordinate structure. -/
def cellIncidenceAffineCoordinates {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) : CellIncidenceIndex u v w → ℂ :=
  Sum.elim c.first (Sum.elim c.second (Sum.elim c.third
    (Sum.elim (fun p => (c.secondBorel.val : Matrix (Fin n) (Fin n) ℂ) p.val.1 p.val.2)
      (fun p => (c.thirdBorel.val : Matrix (Fin n) (Fin n) ℂ) p.val.1 p.val.2))))

/-- On Borel coordinates, the affine extension is the incidence parameter pair. -/
theorem affineCellIncidenceParameters_left_inv {n : ℕ}
    {u v w : Equiv.Perm (Fin n)} (c : CellIncidenceCoordinates u v w) :
    affineCellIncidenceParameters u v w (cellIncidenceAffineCoordinates c) =
      ((cellIncidenceParameters c).1.val, (cellIncidenceParameters c).2.val) := by
  simp only [affineCellIncidenceParameters, cellIncidenceAffineCoordinates,
    Sum.elim_inl, Sum.elim_inr, upperMatrixLinear_coordinates c.secondBorel.prop,
    upperMatrixLinear_coordinates c.thirdBorel.prop, cellIncidenceParameters,
    Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_inv, coe_cellFrame]

/-- The universal polynomial coordinates of the affine incidence projection. -/
def incidenceParameterPolynomials {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    MatrixPairIndex n → MvPolynomial (CellIncidenceIndex u v w) ℂ :=
  matrixPairEntries (affineCellIncidenceParameters u v w MvPolynomial.X)

/-- Evaluation of the universal polynomials gives the explicit affine projection. -/
theorem aeval_incidenceParameterPolynomials {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (a : CellIncidenceIndex u v w → ℂ) :
    (fun i => MvPolynomial.aeval a (incidenceParameterPolynomials u v w i)) =
      matrixPairEntries (affineCellIncidenceParameters u v w a) := by
  have hm := map_affineCellIncidenceParameters
    (R := MvPolynomial (CellIncidenceIndex u v w) ℂ) (S := ℂ) u v w MvPolynomial.X
    (MvPolynomial.aeval (R := ℂ) a).toRingHom
  have heval : (fun i : CellIncidenceIndex u v w =>
      (MvPolynomial.aeval (R := ℂ) a).toRingHom (MvPolynomial.X i)) = a := by
    funext i
    exact MvPolynomial.aeval_X a i
  rw [heval] at hm
  funext i
  cases i with
  | inl p => exact congrArg (fun M => M.1 p.1 p.2) hm
  | inr p => exact congrArg (fun M => M.2 p.1 p.2) hm

end SchubertIntersections
