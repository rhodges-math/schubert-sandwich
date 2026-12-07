import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentProductFactors

/-! # The fixed-size matrix bank reads a principal-tail moment -/

namespace PolynomialSystems.Berkowitz

open RelativizedClasses Matrix

variable {q n N : ℕ} {R : Type*}

/-- The principal tail is indexed in the original matrix without copying rows. -/
def indexedPrincipalTail (A : Matrix (Fin N) (Fin N) R) (hn : n ≤ N) (r : Fin n) :
    Matrix (Fin (n - (r.val + 1))) (Fin (n - (r.val + 1))) R := by
  have hr : r.val < n := r.isLt
  let address (i : Fin (n - (r.val + 1))) : Fin N := ⟨r.val + 1 + i.val, by
    have hi := i.isLt
    omega⟩
  exact A.submatrix address address

/-- The off-diagonal row and column accompany the principal tail. -/
def indexedPrincipalRow (A : Matrix (Fin N) (Fin N) R) (hn : n ≤ N) (r : Fin n)
    (i : Fin (n - (r.val + 1))) : R :=
  A (Fin.castLE hn r) ⟨r.val + 1 + i.val, by have hr := r.isLt; have hi := i.isLt; omega⟩

/-- Read the column below a principal pivot from the active square restriction of the matrix. -/
def indexedPrincipalColumn (A : Matrix (Fin N) (Fin N) R) (hn : n ≤ N) (r : Fin n)
    (i : Fin (n - (r.val + 1))) : R :=
  A ⟨r.val + 1 + i.val, by have hr := r.isLt; have hi := i.isLt; omega⟩ (Fin.castLE hn r)

/-- Fixed-width inputs for one moment. Matrices outside the selected factor
interval are identities. -/
def indexedMomentFactors (A : MatrixWord q) (hn : n ≤ 2 ^ q) (r : Fin n) (k : ℕ) : ℕ →
    MatrixWord q :=
  let L : Matrix (Fin 1) (Fin (n - (r.val + 1))) (ZMod (2 ^ (2 ^ q))) :=
    Matrix.of fun _ j => indexedPrincipalRow A hn r j
  let C : Matrix (Fin (n - (r.val + 1))) (Fin 1) (ZMod (2 ^ (2 ^ q))) :=
    Matrix.of fun i _ => indexedPrincipalColumn A hn r i
  momentFactors (zeroPadded (2 ^ q) L) (zeroPadded (2 ^ q) (indexedPrincipalTail A hn r))
    (zeroPadded (2 ^ q) C) k

/-- Read the row-power-column product from one fixed-size schedule. -/
theorem indexedMomentBank_eval (A : MatrixWord q) (hn : n ≤ 2 ^ q) (r : Fin n)
    (k t : ℕ) (hk : k + 2 ≤ 2 ^ t) (i : Fin (2 ^ q)) :
    (matrixProductBank q t).circuit.eval (matrixProductBankInputs (indexedMomentFactors A hn r k))
      (matrixTerm (0 : Fin (2 ^ q)) (0 : Fin (2 ^ q)) i) =
      modularBit (moment (indexedPrincipalRow A hn r) (indexedPrincipalColumn A hn r)
        (indexedPrincipalTail A hn r) k) i := by
  rw [matrixProductBank_eval, matrixWordBits_term, indexedMomentFactors, momentFactors_prod
    _ _ _ hk]
  apply congrArg (fun z => modularBit z i)
  exact moment_eq_padded_product (indexedPrincipalRow A hn r) (indexedPrincipalColumn A hn r)
    (indexedPrincipalTail A hn r) k ((Nat.sub_le _ _).trans hn) (Nat.two_pow_pos q)

end PolynomialSystems.Berkowitz
