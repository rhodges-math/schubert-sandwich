import SchubertSandwich.SchubertIntersections.PluckerPencilCoordinates
import SchubertSandwich.SchubertIntersections.PluckerBoundaryDerivative
import SchubertSandwich.SchubertIntersections.MonkBruhat

/-! # Nonsingularity of the endpoint polynomial chart

The polynomial endpoint map has a strict derivative in product coordinates.
Its restriction to the boundary is the balanced incidence projection, and its
normal equation is the Plücker parameter with a nonzero upper-frame factor.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert.FinPermutation PolynomialSystems
open scoped Classical

/-- The polynomial endpoint map is strictly differentiable in its tangential and normal
variables. -/
theorem boundaryPencilSystem_strict {n : ℕ} (u y w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hpq : p < q)
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (z : ((CellIncidenceIndex u y w → ℂ) × ℂ) × ℂ) :
    ∃ B : (((CellIncidenceIndex u y w → ℂ) × ℂ) × ℂ) →L[ℂ]
        (((MatrixPairIndex n → ℂ) × ℂ) × ℂ),
      HasStrictFDerivAt
        (fun z => ((matrixPairEntries (affineBoundaryIncidence u y w p q z.1.1 z.1.2),
          affineBoundaryClearedPencil u y w a b cut p q z.1.1 z.1.2 z.2), z.2)) B z := by
  let e := pencilDoubleCoordinates (CellIncidenceIndex u y w)
  let t := boundaryPencilTargetCoordinates u y w hb
  let f := boundaryPencilSquarePolynomials u y w a b cut p q hb
  have hi := e.symm.toContinuousLinearMap.hasStrictFDerivAt (x := z)
  have hf := (system_hasStrictFDerivAt f (e.symm z)).comp z hi
  have ht := (t.toContinuousLinearMap.hasStrictFDerivAt (x := systemEval f (e.symm z))).comp z hf
  refine ⟨t.toContinuousLinearMap.comp
    ((Matrix.mulVecLin (systemJacobian f (e.symm z))).toContinuousLinearMap.comp
      e.symm.toContinuousLinearMap), ?_⟩
  convert! ht using 1
  funext r
  rcases r with ⟨⟨x, s⟩, τ⟩
  exact (boundaryPencilSystem_product u y w a b cut p q hpq hb x s τ).symm

/-- The cleared equation is strictly differentiable in the tangential endpoint coordinates. -/
theorem boundaryPencilEquation_strict {n : ℕ} (u y w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hpq : p < q)
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (x : CellIncidenceIndex u y w → ℂ) (s t : ℂ) :
    ∃ B : (CellIncidenceIndex u y w → ℂ) →L[ℂ] ℂ,
      HasStrictFDerivAt (fun r => affineBoundaryClearedPencil u y w a b cut p q r s t) B x := by
  obtain ⟨B, hB⟩ := boundaryPencilSystem_strict u y w a b cut p q hpq hb ((x, s), t)
  have hi := ((hasStrictFDerivAt_id (𝕜 := ℂ) x).prodMk
    (hasStrictFDerivAt_const (𝕜 := ℂ) s x)).prodMk
      (hasStrictFDerivAt_const (𝕜 := ℂ) t x)
  refine ⟨((ContinuousLinearMap.snd ℂ (MatrixPairIndex n → ℂ) ℂ).comp
    ((ContinuousLinearMap.fst ℂ ((MatrixPairIndex n → ℂ) × ℂ) ℂ).comp B)).comp
      (((ContinuousLinearMap.id ℂ _).prod 0).prod 0), ?_⟩
  convert! (hB.fst.snd.comp x hi) using 1

/-- The transverse matrix projection is strictly differentiable in its cell and normal variables. -/
theorem boundaryIncidence_strict {n : ℕ} (u y w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hpq : p < q)
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (x : CellIncidenceIndex u y w → ℂ) (s : ℂ) :
    ∃ B : ((CellIncidenceIndex u y w → ℂ) × ℂ) →L[ℂ] (MatrixPairIndex n → ℂ),
      HasStrictFDerivAt (fun r => matrixPairEntries
        (affineBoundaryIncidence u y w p q r.1 r.2)) B (x, s) := by
  obtain ⟨B, hB⟩ := boundaryPencilSystem_strict u y w a b cut p q hpq hb ((x, s), 0)
  have hi := (hasStrictFDerivAt_id (𝕜 := ℂ) (x, s)).prodMk
    (hasStrictFDerivAt_const (𝕜 := ℂ) (0 : ℂ) (x, s))
  refine ⟨((ContinuousLinearMap.fst ℂ (MatrixPairIndex n → ℂ) ℂ).comp
    ((ContinuousLinearMap.fst ℂ ((MatrixPairIndex n → ℂ) × ℂ) ℂ).comp B)).comp
      ((ContinuousLinearMap.id ℂ _).prod 0), ?_⟩
  convert! (hB.fst.fst.comp (x, s) hi) using 1

/-- The normal coefficient of the cleared endpoint equation is a product of upper-unit pivots. -/
theorem boundaryPencil_normal_ne_zero {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q))
    (c : CellIncidenceCoordinates u y w) :
    affineBoundaryClearedPencil u y w (y * Equiv.swap p q) w cut p q
      (cellIncidenceAffineCoordinates c) 1 0 ≠ 0 := by
  rw [affineBoundaryClearedPencil_self u y w cut p q hs.2.1 hs.2.2.1 hs.values_lt]
  dsimp only [cellIncidenceAffineCoordinates, Sum.elim_inl, Sum.elim_inr]
  rw [upperMatrixLinear_coordinates c.thirdBorel.property]
  simp only [mul_one, zero_mul, add_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => upperUnits_diag_ne_zero c.thirdBorel _)

/-- A regular balanced boundary intersection has an invertible augmented pencil derivative. -/
theorem boundaryPencilSystem_regular {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q))
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (x : CellIncidenceIndex u y w → ℂ)
    (hdet : MvPolynomial.aeval x (incidenceJacobianPolynomial u y w hb) ≠ 0)
    (hnormal : affineBoundaryClearedPencil u y w (y * Equiv.swap p q) w cut p q x 1 0 ≠ 0) :
    ∃ A : (((CellIncidenceIndex u y w → ℂ) × ℂ) × ℂ) ≃L[ℂ]
        (((MatrixPairIndex n → ℂ) × ℂ) × ℂ),
      HasStrictFDerivAt
        (fun z => ((matrixPairEntries (affineBoundaryIncidence u y w p q z.1.1 z.1.2),
          affineBoundaryClearedPencil u y w (y * Equiv.swap p q) w cut p q
            z.1.1 z.1.2 z.2), z.2)) A.toContinuousLinearMap ((x, 0), 0) := by
  let f : (CellIncidenceIndex u y w → ℂ) × ℂ → (MatrixPairIndex n → ℂ) :=
    fun r => matrixPairEntries (affineBoundaryIncidence u y w p q r.1 r.2)
  let δ : (CellIncidenceIndex u y w → ℂ) → ℂ :=
    fun r => affineBoundaryClearedPencil u y w (y * Equiv.swap p q) w cut p q r 1 0
  let ε : (CellIncidenceIndex u y w → ℂ) → ℂ :=
    fun r => affineBoundaryClearedPencil u y w (y * Equiv.swap p q) w cut p q r 0 1
  obtain ⟨A, hA⟩ := balancedIncidence_strictEquiv u y w hb x hdet
  obtain ⟨B, hB⟩ := boundaryIncidence_strict u y w (y * Equiv.swap p q) w
    cut p q hs.1 hb x 0
  obtain ⟨dδ, hδ⟩ := boundaryPencilEquation_strict u y w (y * Equiv.swap p q) w
    cut p q hs.1 hb x 1 0
  obtain ⟨dε, hε⟩ := boundaryPencilEquation_strict u y w (y * Equiv.swap p q) w
    cut p q hs.1 hb x 0 1
  have hT : ∀ r, B (r, 0) = A r :=
    boundaryDerivative_tangent f
      (fun r => matrixPairEntries (affineCellIncidenceParameters u y w r)) x B
      A.toContinuousLinearMap hB hA
      (fun r => congrArg matrixPairEntries (affineBoundaryIncidence_zero u y w p q r))
  let C := monkBoundaryDifferential A (B (0, 1)) 0 (δ x) (ε x) hnormal
  refine ⟨C, ?_⟩
  have h := boundaryPencil_hasStrictFDerivAt f δ ε x B dδ dε A hT hB hδ hε hnormal
  have heq :
      (fun z : ((CellIncidenceIndex u y w → ℂ) × ℂ) × ℂ =>
        ((f z.1, δ z.1.1 * z.1.2 + z.2 * ε z.1.1), z.2)) =
      (fun z => ((matrixPairEntries (affineBoundaryIncidence u y w p q z.1.1 z.1.2),
        affineBoundaryClearedPencil u y w (y * Equiv.swap p q) w cut p q
          z.1.1 z.1.2 z.2), z.2)) := by
    funext z
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · dsimp only [δ, ε]
        simp only [affineBoundaryClearedPencil_self u y w cut p q hs.2.1 hs.2.2.1
          hs.values_lt, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    · rfl
  rw [heq] at h
  exact h

/-- The formal endpoint Jacobian is nonzero at every regular balanced crossing boundary point. -/
theorem boundaryPencilJacobian_ne_zero {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q))
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (x : CellIncidenceIndex u y w → ℂ)
    (hdet : MvPolynomial.aeval x (incidenceJacobianPolynomial u y w hb) ≠ 0)
    (hnormal : affineBoundaryClearedPencil u y w (y * Equiv.swap p q) w cut p q x 1 0 ≠ 0) :
    MvPolynomial.aeval
      ((pencilDoubleCoordinates (CellIncidenceIndex u y w)).symm ((x, 0), 0))
      (boundaryPencilJacobian u y w (y * Equiv.swap p q) w cut p q hb) ≠ 0 := by
  let e := pencilDoubleCoordinates (CellIncidenceIndex u y w)
  let t := boundaryPencilTargetCoordinates u y w hb
  let f := boundaryPencilSquarePolynomials u y w (y * Equiv.swap p q) w cut p q hb
  obtain ⟨A, hA⟩ := boundaryPencilSystem_regular u y w cut p q hs hb x hdet hnormal
  let L := (e.trans A).trans t.symm
  have heq :
      (fun r => t.symm ((matrixPairEntries
        (affineBoundaryIncidence u y w p q (e r).1.1 (e r).1.2),
          affineBoundaryClearedPencil u y w (y * Equiv.swap p q) w cut p q
            (e r).1.1 (e r).1.2 (e r).2), (e r).2)) = systemEval f := by
    funext r
    have h := boundaryPencilSystem_product u y w (y * Equiv.swap p q) w
      cut p q hs.1 hb (e r).1.1 (e r).1.2 (e r).2
    have hr : ((e r).1, (e r).2) = e r := Prod.eta _
    rw [hr, ContinuousLinearEquiv.symm_apply_apply] at h
    exact (t.symm_apply_eq.mpr h.symm)
  have hi := e.toContinuousLinearMap.hasStrictFDerivAt
    (x := e.symm ((x, 0), 0))
  have h := (t.symm.toContinuousLinearMap.hasStrictFDerivAt
    (x := ((matrixPairEntries (affineBoundaryIncidence u y w p q x 0),
      affineBoundaryClearedPencil u y w (y * Equiv.swap p q) w cut p q x 0 0), 0))).comp
        (e.symm ((x, 0), 0)) (hA.comp (e.symm ((x, 0), 0)) hi)
  have hL : HasStrictFDerivAt (systemEval f) L.toContinuousLinearMap
      (e.symm ((x, 0), 0)) := by
    convert! h using 1
    · exact heq.symm
  change MvPolynomial.aeval _ (systemJacobianPolynomial f) ≠ 0
  rw [aeval_systemJacobianPolynomial]
  exact pencilJacobian_ne_zero f _ L hL

/-- Endpoint cell/Borel coordinates have nonsingular augmented Jacobian whenever the
balanced one is regular. -/
theorem boundaryPencilJacobian_regular {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q))
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (c : CellIncidenceCoordinates u y w)
    (hdet : MvPolynomial.aeval (cellIncidenceAffineCoordinates c)
      (incidenceJacobianPolynomial u y w hb) ≠ 0) :
    MvPolynomial.aeval
      ((pencilDoubleCoordinates (CellIncidenceIndex u y w)).symm
        ((cellIncidenceAffineCoordinates c, 0), 0))
      (boundaryPencilJacobian u y w (y * Equiv.swap p q) w cut p q hb) ≠ 0 :=
  boundaryPencilJacobian_ne_zero u y w cut p q hs hb _ hdet
    (boundaryPencil_normal_ne_zero u y w cut p q hs c)

end SchubertIntersections
