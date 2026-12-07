import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.IndexedMoments

/-! # Direct addresses of all the Berkowitz Toeplitz factors -/

namespace PolynomialSystems.Berkowitz

open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Address factor `r` in the original matrix, followed by the coefficient
column and identity padding. -/
noncomputable def indexedToeplitzFactor (N : ℕ) (M : Matrix (Fin n) (Fin n) R) (r : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  if h : r < n then
    let i : Fin n := ⟨r, h⟩
    zeroPadded (N + 1) (toeplitz (M i i) (indexedPrincipalRow M le_rfl i)
      (indexedPrincipalColumn M le_rfl i) (indexedPrincipalTail M le_rfl i))
  else if r = n then zeroPadded (N + 1) (fun (_ : Fin 1) (_ : Fin 1) => 1)
  else 1

private theorem zeroPadded_toeplitz_eq {u v : ℕ} (h : u = v) (N : ℕ)
    {a a' : R} (ha : a = a') {row col : Fin u → R} {row' col' : Fin v → R}
    {M : Matrix (Fin u) (Fin u) R} {M' : Matrix (Fin v) (Fin v) R}
    (hr : ∀ i, row i = row' (Fin.cast h i)) (hc : ∀ i, col i = col' (Fin.cast h i))
    (hm : ∀ i j, M i j = M' (Fin.cast h i) (Fin.cast h j)) :
    zeroPadded N (toeplitz a row col M) = zeroPadded N (toeplitz a' row' col' M') := by
  subst v
  subst a'
  have hr' : row = row' := funext hr
  have hc' : col = col' := funext hc
  have hm' : M = M' := Matrix.ext hm
  rw [hr', hc', hm']

private theorem indexedToeplitzFactor_zero (N : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    indexedToeplitzFactor N M 0 = zeroPadded (N + 1) (step M) := by
  rw [indexedToeplitzFactor, dite_eq_left (Nat.zero_lt_succ _), step]
  have h : n + 1 - ((0 : Fin (n + 1)).val + 1) = n := by simp
  apply zeroPadded_toeplitz_eq h _ rfl
  · intro j
    simp only [indexedPrincipalRow, Fin.val_zero]
    apply congrArg₂ M
    · rfl
    · apply Fin.ext
      change 1 + j.val = j.val + 1
      exact Nat.add_comm _ _
  · intro j
    simp only [indexedPrincipalColumn, Fin.val_zero]
    apply congrArg₂ M
    · apply Fin.ext
      change 1 + j.val = j.val + 1
      exact Nat.add_comm _ _
    · rfl
  · intro i j
    simp only [indexedPrincipalTail, tail, Matrix.submatrix_apply]
    apply congrArg₂ M
    · apply Fin.ext
      change 1 + i.val = i.val + 1
      exact Nat.add_comm _ _
    · apply Fin.ext
      change 1 + j.val = j.val + 1
      exact Nat.add_comm _ _

private theorem indexedToeplitzFactor_succ (N : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (r : ℕ) :
    indexedToeplitzFactor N M (r + 1) = indexedToeplitzFactor N (tail M) r := by
  by_cases h : r < n
  · have hs : r + 1 < n + 1 := Nat.succ_lt_succ h
    rw [indexedToeplitzFactor, indexedToeplitzFactor, dite_eq_left hs, dite_eq_left h]
    let i : Fin n := ⟨r, h⟩
    let i' : Fin (n + 1) := ⟨r + 1, hs⟩
    have hLen : n + 1 - (i'.val + 1) = n - (i.val + 1) := by
      change n + 1 - (r + 1 + 1) = n - (r + 1)
      omega
    change zeroPadded (N + 1) (toeplitz (M i' i') (indexedPrincipalRow M le_rfl i')
      (indexedPrincipalColumn M le_rfl i') (indexedPrincipalTail M le_rfl i')) =
      zeroPadded (N + 1) (toeplitz (tail M i i) (indexedPrincipalRow (tail M) le_rfl i)
        (indexedPrincipalColumn (tail M) le_rfl i) (indexedPrincipalTail (tail M) le_rfl i))
    apply zeroPadded_toeplitz_eq hLen _ rfl
    · intro j
      simp only [indexedPrincipalRow, tail, Matrix.submatrix_apply]
      apply congrArg₂ M <;> apply Fin.ext <;>
        simp only [i, i', Fin.val_mk, Fin.val_castLE, Fin.val_succ, Fin.val_cast]
      omega
    · intro j
      simp only [indexedPrincipalColumn, tail, Matrix.submatrix_apply]
      apply congrArg₂ M <;> apply Fin.ext <;>
        simp only [i, i', Fin.val_mk, Fin.val_castLE, Fin.val_succ, Fin.val_cast]
      omega
    · intro j k
      simp only [indexedPrincipalTail, tail, Matrix.submatrix_apply]
      apply congrArg₂ M <;> apply Fin.ext <;>
        simp only [i, i', Fin.val_mk, Fin.val_succ, Fin.val_cast] <;> omega
  · have hs : ¬r + 1 < n + 1 := fun hs => h (Nat.lt_of_succ_lt_succ hs)
    rw [indexedToeplitzFactor, indexedToeplitzFactor, dite_eq_right hs, dite_eq_right h]
    by_cases hEq : r = n
    · subst r
      simp only [ite_true]
    · have hNe : r + 1 ≠ n + 1 := fun he => hEq (Nat.succ.inj he)
      rw [ite_eq_right hEq, ite_eq_right hNe]

/-- An addressable factor is exactly the corresponding element of the
proved characteristic-product recurrence. -/
theorem indexedToeplitzFactor_eq_getD (N : ℕ) (M : Matrix (Fin n) (Fin n) R) (r : ℕ) :
    indexedToeplitzFactor N M r = (paddedFactors N n M).getD r 1 := by
  induction n generalizing r with
  | zero =>
    cases r <;> simp [indexedToeplitzFactor, paddedFactors, product]
  | succ n ih =>
    cases r with
    | zero =>
      rw [indexedToeplitzFactor_zero, paddedFactors, List.getD_cons_zero]
    | succ r =>
      rw [indexedToeplitzFactor_succ, paddedFactors, List.getD_cons_succ]
      exact ih (tail M) r

end PolynomialSystems.Berkowitz
