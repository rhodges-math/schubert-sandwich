import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Determinants and Cramer columns in a larger fixed register matrix -/

namespace PolynomialSystems.MatrixPadding

variable {R : Type*} [CommRing R]

/-- Extend a square matrix by a disjoint identity block. -/
def identityPad {n width : ℕ} (_h : n ≤ width) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin width) (Fin width) R :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if j.val < n then 0 else if i = j then 1 else 0

/-- A substituted Cramer column is zero in the added identity block. -/
def identityPadColumn {n width : ℕ} (_h : n ≤ width) (b : Fin n → R) : Fin width → R :=
  fun i => if hi : i.val < n then b ⟨i.val, hi⟩ else 0

private theorem identityPad_reindex {n width : ℕ} (h : n ≤ width)
    (A : Matrix (Fin n) (Fin n) R) :
    let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
    Matrix.reindex e.symm e.symm (identityPad h A) =
      Matrix.fromBlocks A 0 0 (1 : Matrix (Fin (width - n)) (Fin (width - n)) R) := by
  let e : Fin n ⊕ Fin (width - n) ≃ Fin width :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  have left (i : Fin n) : (e (.inl i)).val < n := i.isLt
  have right (i : Fin (width - n)) : ¬ (e (.inr i)).val < n := by
    change ¬ n + i.val < n
    omega
  apply Matrix.ext
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change identityPad h A (e (.inl i)) (e (.inl j)) = A i j
      rw [identityPad, dite_eq_left (left i), dite_eq_left (left j)]
      rfl
    | inr j =>
      change identityPad h A (e (.inl i)) (e (.inr j)) = 0
      rw [identityPad, dite_eq_left (left i), dite_eq_right (right j)]
  | inr i =>
    cases j with
    | inl j =>
      change identityPad h A (e (.inr i)) (e (.inl j)) = 0
      rw [identityPad, dite_eq_right (right i), ite_eq_left (left j)]
    | inr j =>
      change identityPad h A (e (.inr i)) (e (.inr j)) =
        (1 : Matrix (Fin (width - n)) (Fin (width - n)) R) i j
      rw [identityPad, dite_eq_right (right i), ite_eq_right (right j)]
      simp only [e.injective.eq_iff, Sum.inr.injEq, Matrix.one_apply]

/-- The determinant is unchanged when the unused addresses are given identity entries. -/
theorem det_identityPad {n width : ℕ} (h : n ≤ width) (A : Matrix (Fin n) (Fin n) R) :
    (identityPad h A).det = A.det := by
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  rw [← Matrix.det_reindex_self e.symm, identityPad_reindex, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]

/-- A given Cramer column extends by zeros outside the leading square. -/
theorem updateCol_identityPad {n width : ℕ} (h : n ≤ width)
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (k : Fin n) :
    (identityPad h A).updateCol (k.castLE h) (identityPadColumn h b) =
      identityPad h (A.updateCol k b) := by
  apply Matrix.ext
  intro i j
  by_cases he : j = k.castLE h
  · subst j
    simp only [Matrix.updateCol_self, identityPadColumn, identityPad, Fin.val_castLE, k.isLt,
      dite_true, ite_true]
  · have hne : j.val ≠ k.val := fun hv => he (Fin.ext hv)
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;>
      simp [Matrix.updateCol, identityPad, he, hi, hj, Fin.ext_iff, hne]

/-- Cramer's numerator in an active column is unchanged by identity padding. -/
theorem cramer_identityPad {n width : ℕ} (h : n ≤ width) (A : Matrix (Fin n) (Fin n) R)
    (b : Fin n → R) (k : Fin n) :
    (identityPad h A).cramer (identityPadColumn h b) (k.castLE h) = A.cramer b k := by
  rw [Matrix.cramer_apply, updateCol_identityPad, det_identityPad, Matrix.cramer_apply]

end PolynomialSystems.MatrixPadding
