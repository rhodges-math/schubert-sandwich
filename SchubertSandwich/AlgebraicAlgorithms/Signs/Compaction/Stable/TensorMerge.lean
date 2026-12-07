import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.Subsystem
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignTensor.Matrix
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.TernaryQueryMatrix

/-! # The exact compressed table of a fixed-capacity tensor merge -/

namespace PolynomialSystems

open RelativizedClasses Matrix

variable {X I J : Type*} [Fintype I] [Fintype J]

/-- Reading a padded slot supplies the two child coordinate slices. -/
def signTensorSlice {A : Type*} {m n left right : ℕ} (l : Fin m → I → A) (r : Fin n → J → A)
    (default : A) (i : Fin (left * right)) : I ⊕ J → A :=
  let p := signTensorPair i
  Sum.elim (fun j => if h : p.1.val < m then l ⟨p.1.val, h⟩ j else default)
    (fun j => if h : p.2.val < n then r ⟨p.2.val, h⟩ j else default)

/-- A label formed from two child indices decodes to an active row and column of the tensor grid. -/
theorem signTensorLabel_active {m n left right : ℕ} (hl : m ≤ left) (hr : n ≤ right) (a : Fin m)
    (b : Fin n) :
    let pair := signTensorPair (signTensorLabel hl hr a b)
    pair.1.val < m ∧ pair.2.val < n := by
  have he : signTensorPair (signTensorLabel hl hr a b) = (a.castLE hl, b.castLE hr) :=
    (signTensorPairEquiv left right).apply_symm_apply _
  rw [he]
  exact ⟨a.isLt, b.isLt⟩

omit [Fintype I] [Fintype J] in
private theorem signTensorSlice_label {A : Type*} {m n left right : ℕ}
    (hl : m ≤ left) (hr : n ≤ right) (l : Fin m → I → A) (r : Fin n → J → A)
    (default : A) (a : Fin m) (b : Fin n) :
    signTensorSlice l r default (signTensorLabel hl hr a b) = Sum.elim (l a) (r b) := by
  have he : signTensorPair (signTensorLabel hl hr a b) = (a.castLE hl, b.castLE hr) :=
    (signTensorPairEquiv left right).apply_symm_apply _
  simp only [signTensorSlice, he, Fin.val_castLE, a.isLt, b.isLt, dite_true]

private theorem signTensorSlice_entry {m n left right : ℕ} (hl : m ≤ left) (hr : n ≤ right)
    (l : Fin m → I → SignType) (r : Fin n → J → SignType)
    (q : Fin m → I → Fin 3) (s : Fin n → J → Fin 3)
    (row : Fin (left * right)) (h : (signTensorPair row).1.val < m ∧ (signTensorPair row).2.val < n)
    (a : Fin m) (b : Fin n) :
    signTensorQueryMatrix hl hr (ternaryQueryMatrix q l) (ternaryQueryMatrix s r)
      row (signTensorLabel hl hr a b) =
    ternaryQueryMatrix (signTensorSlice q s 0) (signTensorSlice l r .zero) row
      (signTensorLabel hl hr a b) := by
  rw [signTensorQueryMatrix_entry_label, dite_eq_left h]
  have hQ : signTensorSlice q s 0 row = Sum.elim (q ⟨_, h.1⟩) (s ⟨_, h.2⟩) := by
    simp only [signTensorSlice, h.1, h.2, dite_true]
  simpa only [ternaryQueryMatrix, Matrix.of_apply, hQ, signTensorSlice_label hl hr l r .zero a b]
    using (ternaryCharacter_sumElim (q ⟨_, h.1⟩) (s ⟨_, h.2⟩) (l a) (r b)).symm

/-- An independent tensor row cannot use a padding coordinate in either child. -/
theorem stableTensorRetainedRow_active
    {l : X → I → SignType} {r : X → J → SignType} (L : CompressedSignTable l)
      (R : CompressedSignTable r)
    {left right n : ℕ} (hl : L.size ≤ left) (hr : R.size ≤ right) (keep : Fin (left * right) → Bool)
    (hKeep : ∀ j, keep j = true ↔ ∃ x, signTensorLabel hl hr (L.label x) (R.label x) = j)
    (c : Fin n ≃ {j // keep j = true}) (row : Fin (left * right)) :
    let A := signTensorQueryMatrix hl hr (ternaryQueryMatrix L.query L.pattern)
      (ternaryQueryMatrix R.query R.pattern)
    retainQueryRow (A.submatrix id (Subtype.val ∘ c)) row →
      (signTensorPair row).1.val < L.size ∧ (signTensorPair row).2.val < R.size := by
  intro A hRow
  by_contra hn
  apply not_retainQueryRow_of_zero _ row ?_ hRow
  intro col
  obtain ⟨y, hy⟩ := (hKeep (c col).val).mp (c col).property
  change A row (c col).val = 0
  rw [← hy]
  exact (signTensorQueryMatrix_entry_label hl hr _ _ row (L.label y) (R.label y)).trans
    (dite_eq_right hn)

/-- A fixed tensor square after stable row and column selection represents the joint signs. -/
noncomputable def compressedSignTableOfStableTensor
    {l : X → I → SignType} {r : X → J → SignType} (L : CompressedSignTable l)
      (R : CompressedSignTable r)
    {left right : ℕ} (hl : L.size ≤ left) (hr : R.size ≤ right) (keep : Fin (left * right) → Bool)
    (hKeep : ∀ j, keep j = true ↔ ∃ x, signTensorLabel hl hr (L.label x) (R.label x) = j) :
    CompressedSignTable (fun x => Sum.elim (l x) (r x)) := by
  let A := signTensorQueryMatrix hl hr (ternaryQueryMatrix L.query L.pattern)
    (ternaryQueryMatrix R.query R.pattern)
  let p := signTensorSlice (left := left) (right := right) L.pattern R.pattern .zero
  let q := signTensorSlice (left := left) (right := right) L.query R.query 0
  let label := fun x => signTensorLabel hl hr (L.label x) (R.label x)
  let c := stableIndicesEquiv keep
  let B := A.submatrix id (Subtype.val ∘ c)
  have hA : IsUnit A := isUnit_signTensorQueryMatrix hl hr _ _ L.query_unit R.query_unit
  have hB : Function.Injective B.mulVec :=
    restrictQueryIndices_mulVec_injective A (Matrix.mulVec_injective_iff_isUnit.mpr hA) keep c
  let e := (finCongr (stableQueryRows_length_eq B hB).symm).trans (stableQueryRowsEquiv B)
  refine compressedSignTableOfOrderedSubsystem _ p q label ?_ A hA keep hKeep ?_ c e ?_
  · intro x
    change signTensorSlice L.pattern R.pattern .zero (signTensorLabel hl hr (L.label x)
      (R.label x)) = _
    rw [signTensorSlice_label, L.label_spec, R.label_spec]
  · intro j k he
    obtain ⟨x, hx⟩ := (hKeep j.val).mp j.property
    obtain ⟨y, hy⟩ := (hKeep k.val).mp k.property
    apply Subtype.ext
    rw [← hx, ← hy]
    have hSame : Sum.elim (L.pattern (L.label x)) (R.pattern (R.label x)) =
        Sum.elim (L.pattern (L.label y)) (R.pattern (R.label y)) := by
      simpa only [p, ← hx, ← hy, signTensorSlice_label] using he
    have hL : L.label x = L.label y :=
      L.pattern_injective (funext fun i => congrFun hSame (.inl i))
    have hR : R.label x = R.label y :=
      R.pattern_injective (funext fun j => congrFun hSame (.inr j))
    rw [hL, hR]
  · intro i j
    obtain ⟨x, hx⟩ := (hKeep (c j).val).mp (c j).property
    let row := (e i).val
    have hRow := stableTensorRetainedRow_active L R hl hr keep hKeep c row (e i).property
    change A row (c j).val = ternaryQueryMatrix q p row (c j).val
    rw [← hx]
    exact signTensorSlice_entry hl hr L.pattern R.pattern L.query R.query row hRow (L.label x)
      (R.label x)

/-- The compressed tensor table has one row for each occupied column of the tensor grid. -/
theorem compressedSignTableOfStableTensor_size {l : X → I → SignType} {r : X → J → SignType}
    (L : CompressedSignTable l) (R : CompressedSignTable r) {left right : ℕ}
    (hl : L.size ≤ left) (hr : R.size ≤ right) (keep : Fin (left * right) → Bool)
    (hKeep : ∀ j, keep j = true ↔ ∃ x, signTensorLabel hl hr (L.label x) (R.label x) = j) :
    (compressedSignTableOfStableTensor L R hl hr keep hKeep).size = (stableIndices keep).length
      := rfl

/-- Read a pattern by joining the child patterns at the corresponding occupied slot. -/
theorem compressedStableTensor_pattern {l : X → I → SignType} {r : X → J → SignType}
    (L : CompressedSignTable l) (R : CompressedSignTable r) {left right : ℕ}
    (hl : L.size ≤ left) (hr : R.size ≤ right) (keep : Fin (left * right) → Bool)
    (hKeep : ∀ j, keep j = true ↔ ∃ x, signTensorLabel hl hr (L.label x) (R.label x) = j)
    (i : Fin (stableIndices keep).length) :
    (compressedSignTableOfStableTensor L R hl hr keep hKeep).pattern i =
      signTensorSlice L.pattern R.pattern .zero (stableIndicesEquiv keep i).val := rfl

/-- Read a query by joining the child queries at the corresponding rank-increasing row of the tensor
matrix restricted to occupied columns. -/
theorem compressedSignTableOfStableTensor_query {l : X → I → SignType} {r : X → J → SignType}
    (L : CompressedSignTable l) (R : CompressedSignTable r) {left right : ℕ}
    (hl : L.size ≤ left) (hr : R.size ≤ right) (keep : Fin (left * right) → Bool)
    (hKeep : ∀ j, keep j = true ↔ ∃ x, signTensorLabel hl hr (L.label x) (R.label x) = j)
    (i : Fin (stableIndices keep).length) :
    let A := signTensorQueryMatrix hl hr (ternaryQueryMatrix L.query L.pattern)
      (ternaryQueryMatrix R.query R.pattern)
    let c := stableIndicesEquiv keep
    let B := A.submatrix id (Subtype.val ∘ c)
    let hA := isUnit_signTensorQueryMatrix hl hr _ _ L.query_unit R.query_unit
    let hB := restrictQueryIndices_mulVec_injective A (Matrix.mulVec_injective_iff_isUnit.mpr
      hA) keep c
    let e := (finCongr (stableQueryRows_length_eq B hB).symm).trans (stableQueryRowsEquiv B)
    (compressedSignTableOfStableTensor L R hl hr keep hKeep).query i =
      signTensorSlice L.query R.query 0 (e i).val := rfl

end PolynomialSystems
