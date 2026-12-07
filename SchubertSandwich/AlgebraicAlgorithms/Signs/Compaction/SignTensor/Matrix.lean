import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignTensor.Payload
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.IdentityPaddedDeterminant
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.SignQueryTensor

/-! # The square query matrix of a fixed-capacity tensor merge -/

namespace RelativizedClasses

open Matrix PolynomialSystems
open scoped Kronecker

/-- Equivalence between the linear slot and the two fixed child slots. -/
def signTensorPairEquiv (left right : ℕ) : Fin (left * right) ≃ Fin left × Fin right where
  toFun := signTensorPair
  invFun pair := ⟨pair.1.val * right + pair.2.val, block_address_lt pair.1 pair.2⟩
  left_inv slot := Fin.ext (by
    change slot.val / right * right + slot.val % right = slot.val
    rw [Nat.mul_comm (slot.val / right), Nat.div_add_mod])
  right_inv pair := signTensorPair_index pair.1 pair.2

/-- Keep both child query matrices invertible in the shared fixed slot dimensions. -/
def signTensorQueryMatrix {R : Type*} [CommRing R] {m n left right : ℕ}
    (hl : m ≤ left) (hr : n ≤ right)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (left * right)) (Fin (left * right)) R :=
  (PolynomialSystems.MatrixPadding.identityPad hl A ⊗ₖ PolynomialSystems.MatrixPadding.identityPad
    hr B).submatrix (signTensorPairEquiv left right)
    (signTensorPairEquiv left right)

/-- The label for a sample's child pair has the same physical row-major order as the payload. -/
def signTensorLabel {m n left right : ℕ} (hl : m ≤ left) (hr : n ≤ right) (a : Fin m) (b : Fin n) :
    Fin (left * right) :=
  (signTensorPairEquiv left right).symm (a.castLE hl, b.castLE hr)

private theorem map_identityPad {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m slots : ℕ} (h : m ≤ slots) (A : Matrix (Fin m) (Fin m) R) :
    (PolynomialSystems.MatrixPadding.identityPad h A).map f
      = PolynomialSystems.MatrixPadding.identityPad h (A.map f) := by
  ext i j
  by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> by_cases he : i = j <;>
    simp [PolynomialSystems.MatrixPadding.identityPad, hi, hj, he]

/-- Mapping coefficients commutes with forming the identity-padded tensor query matrix. -/
theorem map_signTensorQueryMatrix {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m n left right : ℕ} (hl : m ≤ left) (hr : n ≤ right)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    (signTensorQueryMatrix hl hr A B).map f = signTensorQueryMatrix hl hr (A.map f) (B.map f) := by
  rw [signTensorQueryMatrix, signTensorQueryMatrix, ← map_identityPad f, ← map_identityPad f]
  ext i j
  simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, map_mul]

/-- The identity-padded tensor query matrix is invertible when both child matrices are
invertible. -/
theorem isUnit_signTensorQueryMatrix {m n left right : ℕ}
    (hl : m ≤ left) (hr : n ≤ right) (A : Matrix (Fin m) (Fin m) ℚ)
    (B : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (signTensorQueryMatrix hl hr A B) := by
  have hL : IsUnit (PolynomialSystems.MatrixPadding.identityPad hl A) := by
    rw [Matrix.isUnit_iff_isUnit_det, PolynomialSystems.MatrixPadding.det_identityPad]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hR : IsUnit (PolynomialSystems.MatrixPadding.identityPad hr B) := by
    rw [Matrix.isUnit_iff_isUnit_det, PolynomialSystems.MatrixPadding.det_identityPad]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hB
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [signTensorQueryMatrix, Matrix.det_submatrix_equiv_self]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_kronecker_of_isUnit _ _ hL hR)

/-- At an active column pair, an entry is the product of the child entries if both row indices are
active and is zero otherwise. -/
theorem signTensorQueryMatrix_entry_label {R : Type*} [CommRing R] {m n left right : ℕ}
    (hl : m ≤ left) (hr : n ≤ right) (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) (row : Fin (left * right)) (a : Fin m) (b : Fin n) :
    let pair := signTensorPair row
    signTensorQueryMatrix hl hr A B row (signTensorLabel hl hr a b) =
    if h : pair.1.val < m ∧ pair.2.val < n then A ⟨pair.1.val, h.1⟩ a * B ⟨pair.2.val, h.2⟩ b
    else 0 := by
  intro pair
  let e := signTensorPairEquiv left right
  change (PolynomialSystems.MatrixPadding.identityPad hl A ⊗ₖ
    PolynomialSystems.MatrixPadding.identityPad hr B) (e row) (e (e.symm (a.castLE hl,
    b.castLE hr))) = _
  rw [e.apply_symm_apply, Matrix.kronecker_apply]
  change PolynomialSystems.MatrixPadding.identityPad hl A pair.1 (a.castLE hl) *
    PolynomialSystems.MatrixPadding.identityPad hr B pair.2 (b.castLE hr) = _
  by_cases hL : pair.1.val < m <;> by_cases hR : pair.2.val < n <;>
    simp only [PolynomialSystems.MatrixPadding.identityPad, hL, hR, Fin.val_castLE, a.isLt, b.isLt,
      dite_true, dite_false, true_and,
      false_and, and_false, ite_true, zero_mul, mul_zero]

/-- The fixed query-moment order uses the active pair rows and zero on all padded rows. -/
theorem signTensorMoments {R X : Type*} [CommRing R] [Fintype X] {m n left right : ℕ}
    (hl : m ≤ left) (hr : n ≤ right) (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) (a : X → Fin m) (b : X → Fin n) (row : Fin (left * right)) :
    let pair := signTensorPair row
    (∑ x, signTensorQueryMatrix hl hr A B row (signTensorLabel hl hr (a x) (b x))) =
    if h : pair.1.val < m ∧ pair.2.val < n then
      ∑ x, A ⟨pair.1.val, h.1⟩ (a x) * B ⟨pair.2.val, h.2⟩ (b x) else 0 := by
  intro pair
  by_cases h : pair.1.val < m ∧ pair.2.val < n
  · rw [dite_eq_left h]
    apply Finset.sum_congr rfl
    intro x _
    exact (signTensorQueryMatrix_entry_label hl hr A B row (a x) (b x)).trans (dite_eq_left h)
  · rw [dite_eq_right h, ← Finset.sum_const_zero (s := Finset.univ (α := X))]
    apply Finset.sum_congr rfl
    intro x _
    exact (signTensorQueryMatrix_entry_label hl hr A B row (a x) (b x)).trans (dite_eq_right h)

end RelativizedClasses
