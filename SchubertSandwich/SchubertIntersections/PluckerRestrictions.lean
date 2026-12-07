import SchubertSandwich.SchubertIntersections.PluckerMinorCoefficient

/-! # Restrictions of a Plücker section to codimension-one cells

A transposition within the selected columns changes only the sign of the
normalized minor. A transposition outside those columns leaves it unchanged.
Consequently only a transposition crossing the cut can give a zero boundary section.
-/

namespace SchubertIntersections

open FlagVarieties Matrix

variable {R : Type*} [CommRing R] {n r : ℕ}

/-- Exchanging two selected pivots multiplies a Plücker coordinate by the transposition sign. -/
theorem pluckerCoordinate_swap_selected
    (y : Equiv.Perm (Fin n)) (J : Fin r ↪o Fin n) (p q : Fin r)
    (M : Matrix (Fin n) (Fin n) R) :
    pluckerCoordinate (y * Equiv.swap (J p) (J q)) J M =
      Equiv.Perm.sign (Equiv.swap p q) * pluckerCoordinate y J M := by
  have hswap (i : Fin r) : Equiv.swap (J p) (J q) (J i) = J (Equiv.swap p q i) := by
    by_cases hip : i = p
    · subst i
      simp only [Equiv.swap_apply_left]
    · by_cases hiq : i = q
      · subst i
        simp only [Equiv.swap_apply_right]
      · simp only [Equiv.swap_apply_of_ne_of_ne (J.injective.ne hip) (J.injective.ne hiq),
          Equiv.swap_apply_of_ne_of_ne hip hiq]
  have hm : M.submatrix (fun i => (y * Equiv.swap (J p) (J q)) (J i)) J =
      (M.submatrix (fun i => y (J i)) J).submatrix (Equiv.swap p q) id := by
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.Perm.mul_apply, hswap, id_eq]
  rw [pluckerCoordinate, hm, Matrix.det_permute]
  rfl

/-- A transposition of two selected positions gives the constant coordinate minus one. -/
theorem pluckerCutCoordinate_swap_inside
    (y : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (p q : Fin n)
    (hpq : p ≠ q) (hp : p.val ≤ cut.val) (hq : q.val ≤ cut.val)
    (x : CellIndex y → R) :
    pluckerCoordinate (y * Equiv.swap p q) (pluckerCutColumns cut) (cellMatrix y x) = -1 := by
  let i : Fin (cut.val + 1) := ⟨p.val, by omega⟩
  let j : Fin (cut.val + 1) := ⟨q.val, by omega⟩
  have hi : pluckerCutColumns cut i = p := Fin.ext rfl
  have hj : pluckerCutColumns cut j = q := Fin.ext rfl
  have hij : i ≠ j := fun h => hpq (hi.symm.trans ((congrArg (pluckerCutColumns cut) h).trans hj))
  have h := pluckerCoordinate_swap_selected y (pluckerCutColumns cut) i j (cellMatrix y x)
  simpa only [hi, hj, pluckerCoordinate_cellMatrix, Equiv.Perm.sign_swap hij,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_one] using h

/-- A transposition outside the selected positions leaves the normalized coordinate one. -/
theorem pluckerCutCoordinate_swap_outside
    (y : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (p q : Fin n)
    (hp : cut.val < p.val) (hq : cut.val < q.val) (x : CellIndex y → R) :
    pluckerCoordinate (y * Equiv.swap p q) (pluckerCutColumns cut) (cellMatrix y x) = 1 := by
  have hrow (i : Fin (cut.val + 1)) :
      (y * Equiv.swap p q) (pluckerCutColumns cut i) = y (pluckerCutColumns cut i) := by
    have hip : pluckerCutColumns cut i ≠ p := by
      intro heq
      have hi := i.isLt
      have hval := congrArg Fin.val heq
      change i.val = p.val at hval
      omega
    have hiq : pluckerCutColumns cut i ≠ q := by
      intro heq
      have hi := i.isLt
      have hval := congrArg Fin.val heq
      change i.val = q.val at hval
      omega
    exact congrArg y (Equiv.swap_apply_of_ne_of_ne hip hiq)
  simp only [pluckerCoordinate, hrow]
  exact pluckerCoordinate_cellMatrix y (pluckerCutColumns cut) x

end SchubertIntersections
