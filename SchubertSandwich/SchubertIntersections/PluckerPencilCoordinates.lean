import SchubertSandwich.SchubertIntersections.PluckerBoundaryPolynomial
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! # Product coordinates for a pencil and its normal parameter

Splitting off the two singleton summands identifies the indexed polynomial
coordinates with the tangential, normal and parameter product spaces.
-/

noncomputable section

namespace SchubertIntersections

/-- Split a singleton scalar coordinate from a finite coordinate family. -/
def pencilUnitCoordinates (ι : Type*) :
    (ι ⊕ Unit → ℂ) ≃L[ℂ] (ι → ℂ) × ℂ :=
  (ContinuousLinearEquiv.sumPiEquivProdPi ℂ ι Unit (fun _ => ℂ)).trans
    (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℂ (ι → ℂ))
      (ContinuousLinearEquiv.piUnique ℂ (fun _ : Unit => ℂ)))

/-- Product coordinates read the original family and the singleton entry. -/
@[simp] theorem pencilUnitCoordinates_apply (ι : Type*) (x : ι ⊕ Unit → ℂ) :
    pencilUnitCoordinates ι x = (fun i => x (.inl i), x (.inr ())) := rfl

/-- Joining product coordinates restores the family on each summand. -/
@[simp] theorem pencilUnitCoordinates_symm (ι : Type*) (x : ι → ℂ) (s : ℂ) :
    (pencilUnitCoordinates ι).symm (x, s) = Sum.elim x (fun _ => s) := rfl

/-- Separate both the normal coordinate and the scalar pencil parameter. -/
def pencilDoubleCoordinates (ι : Type*) :
    ((ι ⊕ Unit) ⊕ Unit → ℂ) ≃L[ℂ] ((ι → ℂ) × ℂ) × ℂ :=
  (pencilUnitCoordinates (ι ⊕ Unit)).trans
    (ContinuousLinearEquiv.prodCongr (pencilUnitCoordinates ι)
      (ContinuousLinearEquiv.refl ℂ ℂ))

/-- The double product chart reads tangential entries followed by normal and parameter entries. -/
@[simp] theorem pencilDoubleCoordinates_apply (ι : Type*) (x : (ι ⊕ Unit) ⊕ Unit → ℂ) :
    pencilDoubleCoordinates ι x =
      ((fun i => x (.inl (.inl i)), x (.inl (.inr ()))), x (.inr ())) := rfl

/-- Joining the double product chart uses the same nested singleton summands. -/
@[simp] theorem pencilDoubleCoordinates_symm (ι : Type*) (x : ι → ℂ) (s t : ℂ) :
    (pencilDoubleCoordinates ι).symm ((x, s), t) =
      Sum.elim (Sum.elim x (fun _ => s)) (fun _ => t) := rfl

/-- Reindexing a scalar family evaluates at the inverse index permutation. -/
@[simp] theorem pencil_reindex_apply {ι κ : Type*} (e : ι ≃ κ) (f : ι → ℂ) (i : κ) :
    ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : κ => ℂ) e f i = f (e.symm i) := by
  change Equiv.piCongrLeft (fun _ : κ => ℂ) e f i = _
  simp only [Equiv.piCongrLeft_apply, eq_rec_constant]

/-- Reorder the open-cell pencil equations into matrix, equation and scalar product coordinates. -/
def pencilIncidenceTargetCoordinates {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hdim : Schubert.FinPermutation.length u + Schubert.FinPermutation.length v +
      Schubert.FinPermutation.length w =
        2 * Schubert.FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)) + 1) :
    (PencilSourceIndex u v w → ℂ) ≃L[ℂ] ((MatrixPairIndex n → ℂ) × ℂ) × ℂ :=
  (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : PencilTargetIndex n => ℂ)
    (pencilIncidenceOutputEquiv u v w hdim)).trans (pencilDoubleCoordinates (MatrixPairIndex n))

/-- The open-cell system in product coordinates is its matrix projection and cleared pencil
equation. -/
theorem pencilIncidenceSystem_product {n : ℕ} (u v w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1))
    (hdim : Schubert.FinPermutation.length u + Schubert.FinPermutation.length v +
      Schubert.FinPermutation.length w =
        2 * Schubert.FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (x : CellIncidenceIndex u v w → ℂ) (t : ℂ) :
    pencilIncidenceTargetCoordinates u v w hdim
      (PolynomialSystems.systemEval (pencilIncidenceSquarePolynomials u v w a b cut hdim)
        ((pencilUnitCoordinates (CellIncidenceIndex u v w)).symm (x, t))) =
      ((matrixPairEntries (affineCellIncidenceParameters u v w x),
        affineClearedPencil u v w a b cut x t), t) := by
  let z := (pencilUnitCoordinates (CellIncidenceIndex u v w)).symm (x, t)
  have hreindex :
      ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : PencilTargetIndex n => ℂ)
        (pencilIncidenceOutputEquiv u v w hdim)
        (PolynomialSystems.systemEval
          (pencilIncidenceSquarePolynomials u v w a b cut hdim) z) =
      fun i => MvPolynomial.aeval z (pencilIncidencePolynomials u v w a b cut i) := by
    funext i
    rw [pencil_reindex_apply]
    change MvPolynomial.aeval z (pencilIncidencePolynomials u v w a b cut
      (pencilIncidenceOutputEquiv u v w hdim
        ((pencilIncidenceOutputEquiv u v w hdim).symm i))) = _
    rw [Equiv.apply_symm_apply]
  change pencilDoubleCoordinates (MatrixPairIndex n)
    (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : PencilTargetIndex n => ℂ)
      (pencilIncidenceOutputEquiv u v w hdim)
      (PolynomialSystems.systemEval
        (pencilIncidenceSquarePolynomials u v w a b cut hdim) z)) = _
  rw [hreindex, pencilDoubleCoordinates_apply]
  apply Prod.ext
  · apply Prod.ext
    · funext i
      exact aeval_pencilIncidencePolynomials u v w a b cut z (.inl (.inl i))
    · exact aeval_pencilIncidencePolynomials u v w a b cut z (.inl (.inr ()))
  · exact aeval_pencilIncidencePolynomials u v w a b cut z (.inr ())

/-- Reorder the square endpoint equations and split off their equation and parameter coordinates. -/
def boundaryPencilTargetCoordinates {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (hb : Schubert.FinPermutation.length u + Schubert.FinPermutation.length y +
      Schubert.FinPermutation.length w =
        2 * Schubert.FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    (BoundaryPencilSourceIndex u y w → ℂ) ≃L[ℂ] ((MatrixPairIndex n → ℂ) × ℂ) × ℂ :=
  (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : PencilTargetIndex n => ℂ)
    (boundaryPencilOutputEquiv u y w hb)).trans (pencilDoubleCoordinates (MatrixPairIndex n))

/-- Product coordinates of the endpoint system are its matrix projection, pencil equation
and scalar. -/
theorem boundaryPencilSystem_product {n : ℕ} (u y w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hpq : p < q)
    (hb : Schubert.FinPermutation.length u + Schubert.FinPermutation.length y +
      Schubert.FinPermutation.length w =
        2 * Schubert.FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    (x : CellIncidenceIndex u y w → ℂ) (s t : ℂ) :
    boundaryPencilTargetCoordinates u y w hb
      (PolynomialSystems.systemEval (boundaryPencilSquarePolynomials u y w a b cut p q hb)
        ((pencilDoubleCoordinates (CellIncidenceIndex u y w)).symm ((x, s), t))) =
      ((matrixPairEntries (affineBoundaryIncidence u y w p q x s),
        affineBoundaryClearedPencil u y w a b cut p q x s t), t) := by
  let z := (pencilDoubleCoordinates (CellIncidenceIndex u y w)).symm ((x, s), t)
  have hreindex :
      ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : PencilTargetIndex n => ℂ)
        (boundaryPencilOutputEquiv u y w hb)
        (PolynomialSystems.systemEval
          (boundaryPencilSquarePolynomials u y w a b cut p q hb) z) =
      fun i => MvPolynomial.aeval z (boundaryPencilPolynomials u y w a b cut p q i) := by
    funext i
    rw [pencil_reindex_apply]
    change MvPolynomial.aeval z (boundaryPencilPolynomials u y w a b cut p q
      (boundaryPencilOutputEquiv u y w hb ((boundaryPencilOutputEquiv u y w hb).symm i))) = _
    rw [Equiv.apply_symm_apply]
  change pencilDoubleCoordinates (MatrixPairIndex n)
    (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : PencilTargetIndex n => ℂ)
      (boundaryPencilOutputEquiv u y w hb)
      (PolynomialSystems.systemEval
        (boundaryPencilSquarePolynomials u y w a b cut p q hb) z)) = _
  rw [hreindex, pencilDoubleCoordinates_apply]
  apply Prod.ext
  · apply Prod.ext
    · funext i
      exact aeval_boundaryPencilPolynomials u y w a b cut p q hpq z (.inl (.inl i))
    · exact aeval_boundaryPencilPolynomials u y w a b cut p q hpq z (.inl (.inr ()))
  · exact aeval_boundaryPencilPolynomials u y w a b cut p q hpq z (.inr ())

end SchubertIntersections
