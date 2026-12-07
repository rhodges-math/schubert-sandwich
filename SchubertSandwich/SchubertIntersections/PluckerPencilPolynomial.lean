import SchubertSandwich.SchubertIntersections.PluckerPencilClearing
import SchubertSandwich.SchubertIntersections.IncidenceJacobian

/-! # Polynomial equations and critical determinants for a Plücker pencil

The incidence projection is polynomial in its cell and upper-entry coordinates.
Adjoining the pencil parameter and its cleared equation gives a square polynomial
map when the original incidence has relative dimension one.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert.FinPermutation PolynomialSystems MeasureTheory
open scoped Classical

/-- Cell-incidence coordinates together with the scalar pencil parameter. -/
abbrev PencilSourceIndex {n : ℕ} (u v w : Equiv.Perm (Fin n)) :=
  CellIncidenceIndex u v w ⊕ Unit

/-- Matrix parameters, the cleared equation, and the scalar pencil parameter, in that order. -/
abbrev PencilTargetIndex (n : ℕ) := (MatrixPairIndex n ⊕ Unit) ⊕ Unit

/-- The cleared common pencil evaluated on arbitrary affine cell and upper-entry coordinates. -/
def affineClearedPencil {R : Type*} [CommRing R] {n : ℕ}
    (u v w a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (x : CellIncidenceIndex u v w → R) (t : R) : R :=
  pluckerClearedPencil a b cut
    (cellMatrix v (fun p => x (.inr (.inl p))))
    (cellMatrix w (fun p => x (.inr (.inr (.inl p)))))
    (upperMatrixLinear R n (fun p => x (.inr (.inr (.inr (.inl p))))))
    (upperMatrixLinear R n (fun p => x (.inr (.inr (.inr (.inr p)))))) t

/-- On the two open Schubert cells both normalized minors are one,
leaving only the upper factors. -/
theorem affineClearedPencil_self {R : Type*} [CommRing R] {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (x : CellIncidenceIndex u v w → R) (t : R) :
    let U₂ := upperMatrixLinear R n (fun p => x (.inr (.inr (.inr (.inl p)))))
    let U₃ := upperMatrixLinear R n (fun p => x (.inr (.inr (.inr (.inr p)))))
    affineClearedPencil u v w v w cut x t =
      (∏ i : Fin (cut.val + 1), U₃ (pluckerCutColumns cut i) (pluckerCutColumns cut i)) +
        t * (∏ i : Fin (cut.val + 1), U₂ (pluckerCutColumns cut i) (pluckerCutColumns cut i)) := by
  simp only [affineClearedPencil, pluckerClearedPencil,
    pluckerCoordinate_cellMatrix, mul_one]

/-- The affine cleared equation commutes with coefficient homomorphisms. -/
theorem map_affineClearedPencil {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (u v w a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (x : CellIncidenceIndex u v w → R) (t : R) (f : R →+* S) :
    f (affineClearedPencil u v w a b cut x t) =
      affineClearedPencil u v w a b cut (fun i => f (x i)) (f t) := by
  rw [affineClearedPencil, map_pluckerClearedPencil,
    map_cellMatrix, map_cellMatrix, map_upperMatrixLinear, map_upperMatrixLinear]
  rfl

/-- The universal polynomial for the cleared pencil equation on the incidence source. -/
def pencilIncidencePolynomial {n : ℕ} (u v w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) : MvPolynomial (PencilSourceIndex u v w) ℂ :=
  affineClearedPencil u v w a b cut (fun i => MvPolynomial.X (.inl i))
    (MvPolynomial.X (.inr ()))

/-- Evaluation of the universal equation gives the cleared common-frame pencil. -/
theorem aeval_pencilIncidencePolynomial {n : ℕ} (u v w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (x : PencilSourceIndex u v w → ℂ) :
    MvPolynomial.aeval x (pencilIncidencePolynomial u v w a b cut) =
      affineClearedPencil u v w a b cut (fun i => x (.inl i)) (x (.inr ())) := by
  have he (i : PencilSourceIndex u v w) :
      (MvPolynomial.aeval (R := ℂ) x).toRingHom (MvPolynomial.X i) = x i :=
    MvPolynomial.aeval_X x i
  change (MvPolynomial.aeval x).toRingHom (pencilIncidencePolynomial u v w a b cut) = _
  rw [pencilIncidencePolynomial, map_affineClearedPencil]
  simp only [he]

/-- The polynomial map to matrix parameters, the cleared equation and the pencil parameter. -/
def pencilIncidencePolynomials {n : ℕ} (u v w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) : PencilTargetIndex n → MvPolynomial (PencilSourceIndex u v w) ℂ :=
  Sum.elim (Sum.elim
    (fun i => MvPolynomial.rename Sum.inl (incidenceParameterPolynomials u v w i))
    (fun _ => pencilIncidencePolynomial u v w a b cut))
    (fun _ => MvPolynomial.X (.inr ()))

/-- Evaluation of the pencil tuple gives its matrix projection, cleared equation and parameter. -/
theorem aeval_pencilIncidencePolynomials {n : ℕ} (u v w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (x : PencilSourceIndex u v w → ℂ) (i : PencilTargetIndex n) :
    MvPolynomial.aeval x (pencilIncidencePolynomials u v w a b cut i) =
      Sum.elim (Sum.elim
        (matrixPairEntries (affineCellIncidenceParameters u v w (fun j => x (.inl j))))
        (fun _ => affineClearedPencil u v w a b cut (fun j => x (.inl j)) (x (.inr ()))))
        (fun _ => x (.inr ())) i := by
  rcases i with (i | ⟨⟩) | ⟨⟩
  · simpa only [pencilIncidencePolynomials, Sum.elim_inl, MvPolynomial.aeval_rename,
      Function.comp_def] using
      congrFun (aeval_incidenceParameterPolynomials u v w (fun j => x (.inl j))) i
  · exact aeval_pencilIncidencePolynomial u v w a b cut x
  · exact MvPolynomial.aeval_X x _

/-- Relative dimension one makes the augmented pencil system square. -/
theorem card_pencilIncidenceIndex {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1) :
    Fintype.card (PencilSourceIndex u v w) = Fintype.card (PencilTargetIndex n) := by
  have hsource : Fintype.card (PencilSourceIndex u v w) =
      Fintype.card (CellIncidenceIndex u v w) + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit]
  have htarget : Fintype.card (PencilTargetIndex n) = Fintype.card (MatrixPairIndex n) + 2 := by
    simp only [PencilTargetIndex, Fintype.card_sum, Fintype.card_unit]
  rw [hsource, htarget, card_cellIncidenceIndex, card_matrixPairIndex, hb]
  have hlongest := two_mul_length_revPerm n
  have hmul : n * (n - 1) + n = n * n := by
    cases n <;> simp
    ring
  omega

/-- Reindex the augmented output by the equally sized incidence-and-parameter coordinates. -/
def pencilIncidenceOutputEquiv {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1) :
    PencilSourceIndex u v w ≃ PencilTargetIndex n :=
  Fintype.equivOfCardEq (card_pencilIncidenceIndex u v w hb)

/-- The square polynomial map whose final equation cuts out the pencil member. -/
def pencilIncidenceSquarePolynomials {n : ℕ} (u v w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (hb : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1) :
    PencilSourceIndex u v w → MvPolynomial (PencilSourceIndex u v w) ℂ :=
  fun i => pencilIncidencePolynomials u v w a b cut (pencilIncidenceOutputEquiv u v w hb i)

/-- The determinant polynomial detecting critical points of the augmented pencil projection. -/
def pencilIncidenceJacobian {n : ℕ} (u v w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (hb : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1) :
    MvPolynomial (PencilSourceIndex u v w) ℂ :=
  systemJacobianPolynomial (pencilIncidenceSquarePolynomials u v w a b cut hb)

private local instance pencilSourceDecEq {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    DecidableEq (PencilSourceIndex u v w) := Classical.decEq _

attribute [local irreducible] pencilIncidenceSquarePolynomials pencilIncidenceJacobian

/-- The formal pencil determinant evaluates to the Jacobian determinant of its square system. -/
theorem aeval_pencilIncidenceJacobian {n : ℕ} (u v w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (x : PencilSourceIndex u v w → ℂ) :
    MvPolynomial.aeval x (pencilIncidenceJacobian u v w a b cut hdim) =
      (systemJacobian (pencilIncidenceSquarePolynomials u v w a b cut hdim) x).det := by
  unfold pencilIncidenceJacobian
  exact aeval_systemJacobianPolynomial
    (pencilIncidenceSquarePolynomials u v w a b cut hdim) x

end SchubertIntersections
