import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.Block

/-! # The rectangular Toeplitz steps and their product -/

noncomputable section

namespace PolynomialSystems.Berkowitz

open Matrix
open scoped BigOperators Polynomial

variable {R : Type*} [CommRing R]

/-- Reversed coefficients in ascending order, padded to one more than the matrix size. -/
def revCoefficients {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Fin (n + 1) → R :=
  fun k => M.charpolyRev.coeff k.val

/-- The reversed characteristic polynomial has degree at most the matrix size. -/
theorem revDegree_le {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.charpolyRev.natDegree ≤ n := by
  nontriviality R
  rw [← Matrix.reverse_charpoly]
  exact (Polynomial.reverse_natDegree_le _).trans (by simp)

/-- Reversed coefficient k is the original coefficient at index size minus k. -/
theorem revCoeff_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) R) {k : ℕ} (hk : k ≤ n) :
    M.charpolyRev.coeff k = M.charpoly.coeff (n - k) := by
  nontriviality R
  rw [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin, Polynomial.revAt_le hk]

/-- The finite coefficient step is lower triangular Toeplitz. -/
def toeplitz {n : ℕ} (a : R) (r c : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 2)) (Fin (n + 1)) R :=
  fun i j => if j.val ≤ i.val then column a r c M (i.val - j.val) else 0

/-- Multiplying one Toeplitz step by the tail coefficients gives the block coefficients. -/
theorem toeplitz_mulVec {n : ℕ} (a : R) (r c : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    (fun k : Fin (n + 2) => (block a r c M).charpolyRev.coeff k.val) =
      toeplitz a r c M *ᵥ revCoefficients M := by
  funext k
  rw [block_charpolyRev_coeff, Finset.Nat.antidiagonal_eq_map', Finset.sum_map]
  simp only [Matrix.mulVec, dotProduct, toeplitz, revCoefficients, ite_mul, zero_mul]
  let f (j : ℕ) := column a r c M (k.val - j) * M.charpolyRev.coeff j
  let g (j : ℕ) := if j ≤ k.val then f j else 0
  change (∑ j ∈ Finset.range (k.val + 1), f j) = ∑ j : Fin (n + 1), g j.val
  rw [Fin.sum_univ_eq_sum_range]
  have hfg : (∑ j ∈ Finset.range (k.val + 1), f j) =
      ∑ j ∈ Finset.range (k.val + 1), g j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).symm
  rw [hfg]
  by_cases hk : k.val ≤ n
  · apply Finset.sum_subset
    · intro j hj
      exact Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (Nat.succ_le_succ hk))
    · intro j _ hj
      rw [Finset.mem_range] at hj
      exact ite_eq_right (by omega)
  · symm
    apply Finset.sum_subset
    · intro j hj
      exact Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (by omega))
    · intro j _ hj
      rw [Finset.mem_range] at hj
      have hz : M.charpolyRev.coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((revDegree_le M).trans_lt (by omega))
      simp only [g, f, hz, mul_zero, ite_self]

/-- Split a finite matrix into its leading coordinate and the remaining ordered coordinates. -/
def splitFirst (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) Sum.inr
  left_inv := by
    rintro (u | i)
    · cases u; rfl
    · simp
  right_inv := by
    refine Fin.cases ?_ (fun i => ?_)
    · rfl
    · simp

/-- Delete the leading row and column. -/
def tail {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin n) (Fin n) R :=
  M.submatrix Fin.succ Fin.succ

/-- The Toeplitz step of a nonempty finite matrix. -/
def step {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin (n + 2)) (Fin (n + 1)) R :=
  toeplitz (M 0 0) (fun i => M 0 i.succ) (fun i => M i.succ 0) (tail M)

/-- The finite step maps the characteristic coefficients of the principal tail to those of M. -/
theorem step_mulVec {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    step M *ᵥ revCoefficients (tail M) = revCoefficients M := by
  have hm : Matrix.reindex (splitFirst n).symm (splitFirst n).symm M =
      block (M 0 0) (fun i => M 0 i.succ) (fun i => M i.succ 0) (tail M) := by
    apply Matrix.ext
    rintro (_ | i) (_ | j) <;> rfl
  have hp := Matrix.charpoly_reindex (splitFirst n).symm M
  rw [hm] at hp
  have hrev := congrArg Polynomial.reverse hp
  simp only [Matrix.reverse_charpoly] at hrev
  funext k
  have h := congrFun
    (toeplitz_mulVec (M 0 0) (fun i => M 0 i.succ) (fun i => M i.succ 0) (tail M)) k
  rw [hrev] at h
  exact h.symm

/-- Multiply the successive rectangular Toeplitz blocks, beginning with the scalar column 1. -/
def product : ∀ (n : ℕ), Matrix (Fin n) (Fin n) R → Matrix (Fin (n + 1)) (Fin 1) R
  | 0, _ => fun _ _ => 1
  | n + 1, M => step M * product n (tail M)

/-- The product of the successive Toeplitz steps is the full characteristic coefficient column. -/
theorem product_eq (n : ℕ) (M : Matrix (Fin n) (Fin n) R) (i : Fin (n + 1)) :
    product n M i 0 = revCoefficients M i := by
  induction n with
  | zero =>
    have hi : i = 0 := by
      apply Fin.ext
      have h := i.isLt
      change i.val = 0
      omega
    subst i
    simp [product, revCoefficients, Matrix.charpolyRev, Matrix.det_isEmpty]
  | succ n ih =>
    rw [product, Matrix.mul_apply]
    simp_rw [ih (tail M)]
    exact congrFun (step_mulVec M) i

/-- Reading the final Toeplitz product entry with the determinant sign yields the determinant. -/
theorem det_eq_product {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.det = (-1) ^ n * product n M (Fin.last n) 0 := by
  rw [product_eq, revCoefficients, Fin.val_last, revCoeff_eq M le_rfl, Nat.sub_self]
  simpa only [Fintype.card_fin] using M.det_eq_sign_charpoly_coeff

end PolynomialSystems.Berkowitz
