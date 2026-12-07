import SchubertSandwich.SchubertIntersections.PluckerMinorVanishing
import SchubertSandwich.SchubertIntersections.PluckerBoundaryCoordinates
import SchubertSandwich.SchubertIntersections.PluckerBoundaryFlags

/-! # The coefficient of a transverse Plücker minor

The initial-column minor is linear in the added transverse entry. Its coefficient
is a principal minor of a lower unitriangular matrix and hence equals one.
-/

namespace SchubertIntersections

open FlagVarieties Matrix

variable {R : Type*} [CommRing R] {n r : ℕ}

private theorem exchanged_principal_minor_unit_column
    (L : Matrix (Fin n) (Fin n) R) (hL : IsLowerUnitriangular L)
    (J : Fin (r + 1) ↪o Fin n) (p : Fin (r + 1)) (q : Fin n)
    (hq : q ∉ Set.range J) :
    ((L.submatrix (fun i => Equiv.swap (J p) q (J i)) J).updateCol p
      (Pi.single p 1)).det = 1 := by
  let A := L.submatrix (fun i => Equiv.swap (J p) q (J i)) J
  let B := A.updateCol p (Pi.single p 1)
  have hother (i : Fin (r + 1)) (hi : i ≠ p) : Equiv.swap (J p) q (J i) = J i :=
    Equiv.swap_apply_of_ne_of_ne (J.injective.ne hi) (fun heq => hq ⟨i, heq⟩)
  have hsub : B.submatrix p.succAbove p.succAbove =
      L.submatrix (fun i => J (p.succAbove i)) (fun i => J (p.succAbove i)) := by
    ext i j
    simp only [B, Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succAbove_ne p j),
      A, hother _ (Fin.succAbove_ne p i)]
  have htri : (L.submatrix (fun i => J (p.succAbove i))
      (fun i => J (p.succAbove i))).IsLowerTriangular := by
    intro i j hij
    exact hL.1 ((J.strictMono (p.strictMono_succAbove hij)))
  have hdet : (B.submatrix p.succAbove p.succAbove).det = 1 := by
    rw [hsub, Matrix.det_of_isLowerTriangular _ htri]
    simp only [Matrix.submatrix_apply, hL.2, Finset.prod_const_one]
  change B.det = 1
  rw [Matrix.det_succ_column B p, Finset.sum_eq_single p]
  · simp only [B, Matrix.updateCol_self, Pi.single_eq_same, mul_one, hdet]
    rw [show (p + p : ℕ) = 2 * p.val by omega]
    simp
  · intro i _ hip
    simp only [B, Matrix.updateCol_self, Pi.single_eq_of_ne hip, mul_zero, zero_mul]
  · exact fun h => False.elim (h (Finset.mem_univ p))

/-- Adding a crossing lower transvection increases the exchanged initial minor by its parameter. -/
theorem pluckerMinor_transverse_lower
    (L : Matrix (Fin n) (Fin n) R) (hL : IsLowerUnitriangular L)
    (J : Fin (r + 1) ↪o Fin n) (p : Fin (r + 1)) (q : Fin n)
    (hJq : ∀ i, J i < q) (t : R) :
    ((L * Matrix.transvection q (J p) t).submatrix
      (fun i => Equiv.swap (J p) q (J i)) J).det =
        (L.submatrix (fun i => Equiv.swap (J p) q (J i)) J).det + t := by
  have hq : q ∉ Set.range J := by
    rintro ⟨i, hi⟩
    exact (hJq i).ne hi
  let A := L.submatrix (fun i => Equiv.swap (J p) q (J i)) J
  have hcol (i : Fin (r + 1)) :
      L (Equiv.swap (J p) q (J i)) q = (Pi.single p (1 : R) : Fin (r + 1) → R) i := by
    by_cases hi : i = p
    · subst i
      simp only [Equiv.swap_apply_left, hL.2, Pi.single_eq_same]
    · rw [Equiv.swap_apply_of_ne_of_ne (J.injective.ne hi) (fun heq => hq ⟨i, heq⟩)]
      simp only [Pi.single_eq_of_ne hi]
      exact hL.1 (hJq i)
  have hm : (L * Matrix.transvection q (J p) t).submatrix
      (fun i => Equiv.swap (J p) q (J i)) J =
        A.updateCol p ((fun i => A i p) + t • (Pi.single p 1 : Fin (r + 1) → R)) := by
    ext i j
    by_cases hj : j = p
    · subst j
      simp only [Matrix.submatrix_apply, Matrix.mul_transvection_apply_same,
        Matrix.updateCol_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcol]
      rfl
    · simp only [Matrix.submatrix_apply,
        Matrix.mul_transvection_apply_of_ne _ _ _ _ (J.injective.ne hj),
        Matrix.updateCol_ne hj, A]
  rw [hm, Matrix.det_updateCol_add, Matrix.updateCol_eq_self,
    Matrix.det_updateCol_smul, exchanged_principal_minor_unit_column L hL J p q hq, mul_one]

/-- The exchanged Plücker coordinate on the transverse cell family is exactly its parameter. -/
theorem pluckerBoundaryCoordinate_cross
    (y : Equiv.Perm (Fin n)) (J : Fin (r + 1) ↪o Fin n) (p : Fin (r + 1))
    (q : Fin n) (hJq : ∀ i, J i < q) (hy : y (J p) < y q)
    (x : CellIndex y → R) (t : R) :
    pluckerCoordinate (y * Equiv.swap (J p) q) J
      (pluckerBoundaryFrame y (J p) q x t) = t := by
  have hq : q ∉ Set.range J := by
    rintro ⟨i, hi⟩
    exact (hJq i).ne hi
  have hzero : ((cellLower y x).submatrix
      (fun i => Equiv.swap (J p) q (J i)) J).det = 0 := by
    have h := pluckerCoordinate_upper_cross_zero y J p q hq hy
      (cellUpper y x) (cellUpper_isUpperTriangular y x)
    have hm : cellUpper y x * permMatrix n y = cellMatrix y x :=
      (cellMatrix_eq_upper_perm y x).symm
    rw [hm] at h
    simpa only [pluckerCoordinate, cellMatrix, PEquiv.toMatrix_toPEquiv_mul,
      Matrix.submatrix_submatrix, Function.comp_def, Equiv.Perm.mul_apply,
      Equiv.symm_apply_apply, id_eq] using h
  have hframe : (pluckerBoundaryFrame y (J p) q x t).submatrix
      (fun i => (y * Equiv.swap (J p) q) (J i)) J =
      (cellLower y x * Matrix.transvection q (J p) t).submatrix
        (fun i => Equiv.swap (J p) q (J i)) J := by
    ext i j
    simp only [pluckerBoundaryFrame_eq_perm, permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      Matrix.submatrix_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply,
      pluckerBoundaryLower, id_eq]
  change ((pluckerBoundaryFrame y (J p) q x t).submatrix
    (fun i => (y * Equiv.swap (J p) q) (J i)) J).det = t
  rw [hframe, pluckerMinor_transverse_lower _ (cellLower_isLowerUnitriangular y x)
    J p q hJq t, hzero, zero_add]

/-- A crossing cut minor has coefficient one along the entire transverse boundary family. -/
theorem pluckerCutCoordinate_boundary
    (y : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (p q : Fin n)
    (hp : p.val ≤ cut.val) (hq : cut.val < q.val) (hy : y p < y q)
    (x : CellIndex y → R) (t : R) :
    pluckerCoordinate (y * Equiv.swap p q) (pluckerCutColumns cut)
      (pluckerBoundaryFrame y p q x t) = t := by
  let j : Fin (cut.val + 1) := ⟨p.val, by omega⟩
  have hj : pluckerCutColumns cut j = p := Fin.ext rfl
  have hcols : ∀ i, pluckerCutColumns cut i < q := by
    intro i
    change i.val < q.val
    have := i.isLt
    omega
  simpa only [hj] using pluckerBoundaryCoordinate_cross y (pluckerCutColumns cut) j q
    hcols (by simpa only [hj] using hy) x t

end SchubertIntersections
