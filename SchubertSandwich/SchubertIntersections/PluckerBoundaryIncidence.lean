import SchubertSandwich.SchubertIntersections.PluckerPencilPolynomial
import SchubertSandwich.SchubertIntersections.PluckerBoundaryFlags
import SchubertSandwich.SchubertIntersections.PluckerMinorCoefficient

/-! # Incidence coordinates in a boundary Schubert neighborhood

Replacing the second cell frame by its transverse polynomial frame extends the
balanced boundary incidence by one normal coordinate. At normal coordinate zero
the map is the original balanced incidence map. The cleared pencil equation is
the normal coordinate times one upper character plus the pencil parameter times the other.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The incidence parameter pair with the second flag in its transverse boundary chart. -/
def affineBoundaryIncidence (u y w : Equiv.Perm (Fin n)) (p q : Fin n)
    (x : CellIncidenceIndex u y w → R) (s : R) :
    Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R :=
  (cellMatrix u (fun i => x (.inl i)) *
    upperMatrixLinear R n (fun i => x (.inr (.inr (.inr (.inl i))))) *
      (pluckerBoundaryFrame y p q (fun i => x (.inr (.inl i))) s)⁻¹,
    cellMatrix u (fun i => x (.inl i)) *
    upperMatrixLinear R n (fun i => x (.inr (.inr (.inr (.inr i))))) *
      (cellMatrix w (fun i => x (.inr (.inr (.inl i)))))⁻¹)

/-- At normal coordinate zero this is the existing balanced cell-incidence projection. -/
theorem affineBoundaryIncidence_zero (u y w : Equiv.Perm (Fin n)) (p q : Fin n)
    (x : CellIncidenceIndex u y w → R) :
    affineBoundaryIncidence u y w p q x 0 = affineCellIncidenceParameters u y w x := by
  simp only [affineBoundaryIncidence, pluckerBoundaryFrame,
    Matrix.transvection_zero, mul_one, affineCellIncidenceParameters]

/-- The transverse incidence projection commutes with coefficient homomorphisms. -/
theorem map_affineBoundaryIncidence {S : Type*} [CommRing S] (f : R →+* S)
    (u y w : Equiv.Perm (Fin n)) (p q : Fin n) (hpq : p < q)
    (x : CellIncidenceIndex u y w → R) (s : R) :
    ((affineBoundaryIncidence u y w p q x s).1.map f,
      (affineBoundaryIncidence u y w p q x s).2.map f) =
      affineBoundaryIncidence u y w p q (fun i => f (x i)) (f s) := by
  unfold affineBoundaryIncidence
  simp only [Matrix.map_mul (f := f), map_cellMatrix, map_upperMatrixLinear]
  rw [Matrix.map_nonsing_inv_of_isUnit_det f _
      (pluckerBoundaryFrame_isUnit_det y p q hpq _ _), map_pluckerBoundaryFrame,
    Matrix.map_nonsing_inv_of_isUnit_det f _ (cellMatrix_isUnit_det w _), map_cellMatrix]

/-- The common pencil equation in the transverse incidence coordinates
after clearing upper factors. -/
def affineBoundaryClearedPencil (u y w a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (p q : Fin n) (x : CellIncidenceIndex u y w → R) (s t : R) : R :=
  pluckerClearedPencil a b cut
    (pluckerBoundaryFrame y p q (fun i => x (.inr (.inl i))) s)
    (cellMatrix w (fun i => x (.inr (.inr (.inl i)))))
    (upperMatrixLinear R n (fun i => x (.inr (.inr (.inr (.inl i))))))
    (upperMatrixLinear R n (fun i => x (.inr (.inr (.inr (.inr i)))))) t

/-- The transverse cleared equation commutes with coefficient homomorphisms. -/
theorem map_affineBoundaryClearedPencil {S : Type*} [CommRing S] (f : R →+* S)
    (u y w a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (p q : Fin n)
    (x : CellIncidenceIndex u y w → R) (s t : R) :
    f (affineBoundaryClearedPencil u y w a b cut p q x s t) =
      affineBoundaryClearedPencil u y w a b cut p q (fun i => f (x i)) (f s) (f t) := by
  rw [affineBoundaryClearedPencil, map_pluckerClearedPencil, map_pluckerBoundaryFrame,
    map_cellMatrix, map_upperMatrixLinear, map_upperMatrixLinear]
  rfl

/-- At a crossing cover, the endpoint equation has a unit upper character
as its normal coefficient. -/
theorem affineBoundaryClearedPencil_self
    (u y w : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (p q : Fin n)
    (hp : p.val ≤ cut.val) (hq : cut.val < q.val) (hy : y p < y q)
    (x : CellIncidenceIndex u y w → R) (s t : R) :
    let U₂ := upperMatrixLinear R n (fun i => x (.inr (.inr (.inr (.inl i)))))
    let U₃ := upperMatrixLinear R n (fun i => x (.inr (.inr (.inr (.inr i)))))
    affineBoundaryClearedPencil u y w (y * Equiv.swap p q) w cut p q x s t =
      (∏ i : Fin (cut.val + 1), U₃ (pluckerCutColumns cut i) (pluckerCutColumns cut i)) * s +
        t * (∏ i : Fin (cut.val + 1), U₂ (pluckerCutColumns cut i) (pluckerCutColumns cut i)) := by
  simp only [affineBoundaryClearedPencil, pluckerClearedPencil,
    pluckerCutCoordinate_boundary y cut p q hp hq hy, pluckerCoordinate_cellMatrix, mul_one]

end SchubertIntersections
