import SchubertSandwich.SchubertIntersections.AffineIncidence

/-!
# The affine open chart of matrix-pair parameters

Matrix entries identify a pair of square matrices with a finite complex
coordinate space. Invertibility of both determinants cuts out a nonempty open
set, homeomorphic to the general-linear parameter pair.
-/

noncomputable section

namespace SchubertIntersections

/-- Reassemble a pair of matrices from its two families of entries. -/
def matrixPairFromEntries {R : Type*} {n : ℕ} (x : MatrixPairIndex n → R) :
    Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R :=
  (fun i j => x (.inl (i, j)), fun i j => x (.inr (i, j)))

/-- Reassembly recovers every matrix pair. -/
@[simp] theorem matrixPairFromEntries_entries {R : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) :
    matrixPairFromEntries (matrixPairEntries M) = M := rfl

/-- Reading entries after reassembly returns the original coordinate vector. -/
@[simp] theorem matrixPairEntries_fromEntries {R : Type*} {n : ℕ}
    (x : MatrixPairIndex n → R) : matrixPairEntries (matrixPairFromEntries x) = x := by
  funext i
  cases i <;> rfl

/-- The two matrix-entry lists form a homeomorphism with the affine coordinate space. -/
def matrixPairEntriesHomeomorph (R : Type*) [TopologicalSpace R] (n : ℕ) :
    (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) ≃ₜ (MatrixPairIndex n → R) where
  toFun := matrixPairEntries
  invFun := matrixPairFromEntries
  left_inv := matrixPairFromEntries_entries
  right_inv := matrixPairEntries_fromEntries
  continuous_toFun := by
    apply continuous_pi
    intro i
    cases i with
    | inl p => exact continuous_fst.matrix_elem p.1 p.2
    | inr p => exact continuous_snd.matrix_elem p.1 p.2
  continuous_invFun := by
    apply Continuous.prodMk
    · apply continuous_matrix
      intro i j
      exact continuous_apply (Sum.inl (i, j) : MatrixPairIndex n)
    · apply continuous_matrix
      intro i j
      exact continuous_apply (Sum.inr (i, j) : MatrixPairIndex n)

/-- The affine matrix-entry open where both matrices are invertible. -/
def invertiblePairEntryDomain (n : ℕ) : Set (MatrixPairIndex n → ℂ) :=
  {x | (matrixPairFromEntries x).1.det ≠ 0 ∧ (matrixPairFromEntries x).2.det ≠ 0}

/-- Nonvanishing of both determinants is open in affine matrix-entry coordinates. -/
theorem isOpen_invertiblePairEntryDomain (n : ℕ) : IsOpen (invertiblePairEntryDomain n) := by
  change IsOpen ({x | (matrixPairFromEntries x).1.det ≠ 0} ∩
    {x | (matrixPairFromEntries x).2.det ≠ 0})
  have h₁ : Continuous (fun x : MatrixPairIndex n → ℂ => (matrixPairFromEntries x).1.det) :=
    (matrixPairEntriesHomeomorph ℂ n).symm.continuous.fst.matrix_det
  have h₂ : Continuous (fun x : MatrixPairIndex n → ℂ => (matrixPairFromEntries x).2.det) :=
    (matrixPairEntriesHomeomorph ℂ n).symm.continuous.snd.matrix_det
  exact (isOpen_ne.preimage h₁).inter (isOpen_ne.preimage h₂)

/-- The identity pair supplies a point of the invertible matrix-entry open in every rank. -/
theorem nonempty_invertiblePairEntryDomain (n : ℕ) : (invertiblePairEntryDomain n).Nonempty := by
  refine ⟨matrixPairEntries (1, 1), ?_⟩
  change (matrixPairFromEntries (matrixPairEntries (1, 1))).1.det ≠ 0 ∧
    (matrixPairFromEntries (matrixPairEntries (1, 1))).2.det ≠ 0
  rw [matrixPairFromEntries_entries]
  simp only [Matrix.det_one, ne_eq, one_ne_zero, not_false_eq_true, and_self]

/-- General-linear parameter pairs identify homeomorphically with the invertible entry open. -/
def generalLinearPairCoordinatesHomeomorph (n : ℕ) :
    (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) ≃ₜ
      invertiblePairEntryDomain n where
  toFun gh := ⟨matrixPairEntries (gh.1.val, gh.2.val), by
    change (matrixPairFromEntries (matrixPairEntries (gh.1.val, gh.2.val))).1.det ≠ 0 ∧
      (matrixPairFromEntries (matrixPairEntries (gh.1.val, gh.2.val))).2.det ≠ 0
    rw [matrixPairFromEntries_entries]
    exact ⟨gh.1.det_ne_zero, gh.2.det_ne_zero⟩⟩
  invFun x :=
    (Matrix.GeneralLinearGroup.mk'' (matrixPairFromEntries x.val).1
      (isUnit_iff_ne_zero.mpr x.prop.1),
      Matrix.GeneralLinearGroup.mk'' (matrixPairFromEntries x.val).2
        (isUnit_iff_ne_zero.mpr x.prop.2))
  left_inv gh := Prod.ext (Units.ext rfl) (Units.ext rfl)
  right_inv x := by
    apply Subtype.ext
    exact matrixPairEntries_fromEntries x.val
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
        Matrix.GeneralLinearGroup (Fin n) ℂ => (gh.1.val, gh.2.val)) :=
      (Units.continuous_val.comp continuous_fst).prodMk
        (Units.continuous_val.comp continuous_snd)
    exact (matrixPairEntriesHomeomorph ℂ n).continuous.comp
      hc
  continuous_invFun := by
    have h₁ : Continuous (fun x : invertiblePairEntryDomain n =>
        (matrixPairFromEntries x.val).1) :=
      (matrixPairEntriesHomeomorph ℂ n).symm.continuous.fst.comp continuous_subtype_val
    have h₂ : Continuous (fun x : invertiblePairEntryDomain n =>
        (matrixPairFromEntries x.val).2) :=
      (matrixPairEntriesHomeomorph ℂ n).symm.continuous.snd.comp continuous_subtype_val
    exact (continuous_matrixUnits_of_continuous _ h₁
      (fun x : invertiblePairEntryDomain n => isUnit_iff_ne_zero.mpr x.prop.1)).prodMk
      (continuous_matrixUnits_of_continuous _ h₂
        (fun x : invertiblePairEntryDomain n => isUnit_iff_ne_zero.mpr x.prop.2))

/-- The general-linear matrix-pair entry map is an open embedding into affine space. -/
theorem isOpenEmbedding_generalLinearPairEntries (n : ℕ) :
    Topology.IsOpenEmbedding (fun gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
      Matrix.GeneralLinearGroup (Fin n) ℂ => matrixPairEntries (gh.1.val, gh.2.val)) :=
  (isOpen_invertiblePairEntryDomain n).isOpenEmbedding_subtypeVal.comp
    (generalLinearPairCoordinatesHomeomorph n).isOpenEmbedding

/-- Any equivalent ordering of the matrix-pair entries gives the same open affine chart. -/
theorem generalLinearPairEntries.isOpenEmbedding_reindex {σ : Type*} {n : ℕ}
    (e : σ ≃ MatrixPairIndex n) :
    Topology.IsOpenEmbedding (fun gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
      Matrix.GeneralLinearGroup (Fin n) ℂ => matrixPairEntries (gh.1.val, gh.2.val) ∘ e) :=
  (Homeomorph.piCongrLeft (Y := fun _ : MatrixPairIndex n => ℂ) e).symm.isOpenEmbedding.comp
    (isOpenEmbedding_generalLinearPairEntries n)

/-- The universal product of the two matrix determinants in affine entry coordinates. -/
def matrixPairDeterminantPolynomial (n : ℕ) : MvPolynomial (MatrixPairIndex n) ℂ :=
  (matrixPairFromEntries
    (MvPolynomial.X : MatrixPairIndex n → MvPolynomial (MatrixPairIndex n) ℂ)).1.det *
  (matrixPairFromEntries
    (MvPolynomial.X : MatrixPairIndex n → MvPolynomial (MatrixPairIndex n) ℂ)).2.det

/-- The universal determinant product evaluates to the two matrix determinants. -/
theorem aeval_matrixPairDeterminantPolynomial (n : ℕ) (x : MatrixPairIndex n → ℂ) :
    MvPolynomial.aeval x (matrixPairDeterminantPolynomial n) =
      (matrixPairFromEntries x).1.det * (matrixPairFromEntries x).2.det := by
  let M := matrixPairFromEntries
    (MvPolynomial.X : MatrixPairIndex n → MvPolynomial (MatrixPairIndex n) ℂ)
  let φ := (MvPolynomial.aeval (R := ℂ) x).toRingHom
  have hM₁ : M.1.map φ = (matrixPairFromEntries x).1 := by
    ext i j
    exact MvPolynomial.aeval_X x (.inl (i, j))
  have hM₂ : M.2.map φ = (matrixPairFromEntries x).2 := by
    ext i j
    exact MvPolynomial.aeval_X x (.inr (i, j))
  have h₁ : φ M.1.det = (M.1.map φ).det := RingHom.map_det φ M.1
  have h₂ : φ M.2.det = (M.2.map φ).det := RingHom.map_det φ M.2
  change φ (M.1.det * M.2.det) = _
  rw [map_mul, h₁, h₂, hM₁, hM₂]

/-- The universal product determinant is a nonzero polynomial in every matrix size. -/
theorem matrixPairDeterminantPolynomial_ne_zero (n : ℕ) :
    matrixPairDeterminantPolynomial n ≠ 0 := by
  intro hzero
  have h := aeval_matrixPairDeterminantPolynomial n (matrixPairEntries (1, 1))
  rw [hzero, map_zero, matrixPairFromEntries_entries, Matrix.det_one, one_mul] at h
  exact zero_ne_one h

/-- The universal determinant product is nonzero at every general-linear pair. -/
theorem matrixPairDeterminantPolynomial.aeval_ne_zero {n : ℕ}
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val))
      (matrixPairDeterminantPolynomial n) ≠ 0 := by
  rw [aeval_matrixPairDeterminantPolynomial, matrixPairFromEntries_entries]
  exact mul_ne_zero gh.1.det_ne_zero gh.2.det_ne_zero

end SchubertIntersections
