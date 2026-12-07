import SchubertSandwich.SchubertIntersections.PluckerBoundaryIncidence

/-! # The polynomial system at a boundary endpoint of the pencil

The balanced cell-incidence coordinates acquire a normal variable and the
pencil parameter. Their matrix projection, cleared equation and parameter
form a square polynomial system on that same coordinate space.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert.FinPermutation PolynomialSystems

/-- Balanced incidence coordinates, the transverse coordinate, and the pencil parameter. -/
abbrev BoundaryPencilSourceIndex {n : ℕ} (u y w : Equiv.Perm (Fin n)) :=
  (CellIncidenceIndex u y w ⊕ Unit) ⊕ Unit

/-- The universal cleared equation in the endpoint's cell, normal and parameter variables. -/
def boundaryPencilEquation {n : ℕ} (u y w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) : MvPolynomial (BoundaryPencilSourceIndex u y w) ℂ :=
  affineBoundaryClearedPencil u y w a b cut p q
    (fun i => MvPolynomial.X (.inl (.inl i)))
    (MvPolynomial.X (.inl (.inr ()))) (MvPolynomial.X (.inr ()))

/-- The universal equation evaluates to the transverse cleared pencil formula. -/
theorem aeval_boundaryPencilEquation {n : ℕ} (u y w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (x : BoundaryPencilSourceIndex u y w → ℂ) :
    MvPolynomial.aeval x (boundaryPencilEquation u y w a b cut p q) =
      affineBoundaryClearedPencil u y w a b cut p q
        (fun i => x (.inl (.inl i))) (x (.inl (.inr ()))) (x (.inr ())) := by
  have he (i : BoundaryPencilSourceIndex u y w) :
      (MvPolynomial.aeval (R := ℂ) x).toRingHom (MvPolynomial.X i) = x i :=
    MvPolynomial.aeval_X x i
  change (MvPolynomial.aeval x).toRingHom (boundaryPencilEquation u y w a b cut p q) = _
  rw [boundaryPencilEquation, map_affineBoundaryClearedPencil]
  simp only [he]

/-- The polynomial endpoint projection in matrix, equation and parameter order. -/
def boundaryPencilPolynomials {n : ℕ} (u y w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) :
    PencilTargetIndex n → MvPolynomial (BoundaryPencilSourceIndex u y w) ℂ :=
  Sum.elim (Sum.elim
    (matrixPairEntries (affineBoundaryIncidence u y w p q
      (fun i => MvPolynomial.X (.inl (.inl i))) (MvPolynomial.X (.inl (.inr ())))))
    (fun _ => boundaryPencilEquation u y w a b cut p q))
    (fun _ => MvPolynomial.X (.inr ()))

/-- Evaluation of the endpoint polynomial tuple gives its matrix, equation and parameter values. -/
theorem aeval_boundaryPencilPolynomials {n : ℕ} (u y w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hpq : p < q)
    (x : BoundaryPencilSourceIndex u y w → ℂ) (i : PencilTargetIndex n) :
    MvPolynomial.aeval x (boundaryPencilPolynomials u y w a b cut p q i) =
      Sum.elim (Sum.elim
        (matrixPairEntries (affineBoundaryIncidence u y w p q
          (fun j => x (.inl (.inl j))) (x (.inl (.inr ())))))
        (fun _ => affineBoundaryClearedPencil u y w a b cut p q
          (fun j => x (.inl (.inl j))) (x (.inl (.inr ()))) (x (.inr ()))))
        (fun _ => x (.inr ())) i := by
  have he (j : BoundaryPencilSourceIndex u y w) :
      (MvPolynomial.aeval (R := ℂ) x).toRingHom (MvPolynomial.X j) = x j :=
    MvPolynomial.aeval_X x j
  have hm := map_affineBoundaryIncidence (MvPolynomial.aeval (R := ℂ) x).toRingHom u y w p q hpq
    (fun j : CellIncidenceIndex u y w => MvPolynomial.X
      (Sum.inl (Sum.inl j) : BoundaryPencilSourceIndex u y w))
    (MvPolynomial.X (Sum.inl (Sum.inr ()) : BoundaryPencilSourceIndex u y w))
  simp only [he] at hm
  rcases i with (i | ⟨⟩) | ⟨⟩
  · rcases i with ⟨i, j⟩ | ⟨i, j⟩
    · exact congrArg (fun z => z.1 i j) hm
    · exact congrArg (fun z => z.2 i j) hm
  · exact aeval_boundaryPencilEquation u y w a b cut p q x
  · exact MvPolynomial.aeval_X x _

/-- The endpoint source has the same dimension as its matrix, equation and parameter target. -/
theorem card_boundaryPencilIndex {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n))) :
    Fintype.card (BoundaryPencilSourceIndex u y w) = Fintype.card (PencilTargetIndex n) := by
  have hsource : Fintype.card (BoundaryPencilSourceIndex u y w) =
      Fintype.card (CellIncidenceIndex u y w) + 2 := by
    simp only [BoundaryPencilSourceIndex, Fintype.card_sum, Fintype.card_unit]
  have htarget : Fintype.card (PencilTargetIndex n) = Fintype.card (MatrixPairIndex n) + 2 := by
    simp only [PencilTargetIndex, Fintype.card_sum, Fintype.card_unit]
  rw [hsource, htarget, card_cellIncidenceIndex_of_balanced u y w hb, card_matrixPairIndex]

/-- Reindex the square endpoint system by its source coordinate indices. -/
def boundaryPencilOutputEquiv {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n))) :
    BoundaryPencilSourceIndex u y w ≃ PencilTargetIndex n :=
  Fintype.equivOfCardEq (card_boundaryPencilIndex u y w hb)

/-- The square polynomial system for the transverse endpoint incidence and its pencil equation. -/
def boundaryPencilSquarePolynomials {n : ℕ} (u y w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n)
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n))) :
    BoundaryPencilSourceIndex u y w → MvPolynomial (BoundaryPencilSourceIndex u y w) ℂ :=
  fun i => boundaryPencilPolynomials u y w a b cut p q (boundaryPencilOutputEquiv u y w hb i)

/-- The formal determinant for regularity in the transverse endpoint chart. -/
def boundaryPencilJacobian {n : ℕ} (u y w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n)
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n))) :
    MvPolynomial (BoundaryPencilSourceIndex u y w) ℂ :=
  systemJacobianPolynomial (boundaryPencilSquarePolynomials u y w a b cut p q hb)

/-- The formal boundary determinant evaluates to the Jacobian of its square polynomial system. -/
theorem aeval_boundaryPencilJacobian {n : ℕ} (u y w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n)
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (x : BoundaryPencilSourceIndex u y w → ℂ) :
    letI : DecidableEq (BoundaryPencilSourceIndex u y w) := Classical.decEq _
    MvPolynomial.aeval x (boundaryPencilJacobian u y w a b cut p q hb) =
      (systemJacobian (boundaryPencilSquarePolynomials u y w a b cut p q hb) x).det :=
  aeval_systemJacobianPolynomial (boundaryPencilSquarePolynomials u y w a b cut p q hb) x

end SchubertIntersections
