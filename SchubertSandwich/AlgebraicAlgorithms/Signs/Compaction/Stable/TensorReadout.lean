import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignTensor.Cramer
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.TableCompression
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.TensorMerge
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.StableIndices

/-! # Physical pattern reads of the ordered joint sign table -/

namespace RelativizedClasses

open PolynomialSystems Matrix

/-- Mark a tensor column when some sample point has that label. -/
noncomputable def tensorOccupiedColumns {X : Type*} {m : ℕ}
    (label : X → Fin m) (j : Fin m) : Bool :=
  @decide (∃ x, label x = j) (Classical.propDecidable _)

/-- A tensor column is marked exactly when it is the label of a sample point. -/
theorem tensorOccupiedColumns_iff {X : Type*} {m : ℕ}
    (label : X → Fin m) (j : Fin m) :
    tensorOccupiedColumns label j = true ↔ ∃ x, label x = j := by
  simp only [tensorOccupiedColumns, decide_eq_true_eq]

/-- For each physical pattern slot, the tensor merge outputs the corresponding
stable row of its exact joint sign table, or zero outside that table. -/
theorem signTensorCompression_pattern {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]
    {l : X → I → SignType} {r : X → J → SignType} (L : CompressedSignTable l)
      (R : CompressedSignTable r)
    {left right q bound wp wq : ℕ} (hl : L.size ≤ left) (hr : R.size ≤ right)
    (h : left * right + 1 ≤ 2 ^ q) (hsize : Fintype.card X ≤ 2 ^ bound)
    (hbits : (left * right + bound) * (left * right) + 1 < 2 ^ q)
    (b : Fin (left * right) → ℤ) (encode : (I ⊕ J → SignType) → Fin wp → Bool)
    (queries : Fin (2 ^ q) → Fin wq → Bool) (slot : Fin (2 ^ q)) (bit : Fin wp) :
    let A := signTensorQueryMatrix hl hr (integerTernaryQueryMatrix L.query L.pattern)
      (integerTernaryQueryMatrix R.query R.pattern)
    let label := fun x => signTensorLabel hl hr (L.label x) (R.label x)
    let keep := tensorOccupiedColumns label
    let T := compressedSignTableOfStableTensor L R hl hr keep (tensorOccupiedColumns_iff label)
    let hm := (Nat.le_succ (left * right)).trans h
    let src := signCramerInputs (integerMatrixWord hm A) (paddedSignMoments b)
    let patterns (i : Fin (2 ^ q)) (j : Fin wp) :=
      if hi : i.val < left * right then encode (signTensorSlice L.pattern R.pattern .zero ⟨i.val,
        hi⟩) j
      else false
    let dataP := (bitSource wp).packBlocks patterns
    let dataQ := (bitSource wq).packBlocks queries
    let k : Fin (2 ^ q * wp) := ⟨slot.val * wp + bit.val, block_address_lt slot bit⟩
    (∀ row, b row = ∑ x, A row (label x)) →
      (signTableCompression q (left * right) wp wq).circuit.eval (signTableCompressionInputs
        src dataP dataQ)
        ⟨k.val, k.isLt.trans_le (Nat.le_add_right _ _)⟩ =
      if hs : slot.val < T.size then encode (T.pattern ⟨slot.val, hs⟩) bit else false := by
  intro A label keep T hm src patterns dataP dataQ k hMom
  have hFlags : (signCramerFlags q (left * right)).circuit.eval src = paddedIndexFlags keep := by
    funext i
    exact signTensorCramerFlags_fromTables L R hl hr h hsize hbits b i hMom
  have hrRead := signTableCompression_patternAt (m := left * right) src patterns queries slot bit
  refine hrRead.trans ?_
  rw [hFlags]
  change (((stableIndices (paddedIndexFlags keep))[slot.val]?).map (fun i => patterns i
    bit)).getD false = _
  rw [stableIndices_paddedRead hm keep]
  have hPayload : ((fun i => patterns i bit) ∘ Fin.castLE hm) =
      fun j => encode (signTensorSlice L.pattern R.pattern .zero j) bit := by
    funext j
    exact dite_eq_left j.isLt
  rw [hPayload]
  have hSize : T.size = (stableIndices keep).length :=
    compressedSignTableOfStableTensor_size L R hl hr keep _
  by_cases hs : slot.val < (stableIndices keep).length
  · have hs' : slot.val < T.size := by rwa [hSize]
    rw [List.getElem?_eq_getElem hs, Option.map_some, Option.getD_some, dite_eq_left hs']
    let i : Fin (stableIndices keep).length := ⟨slot.val, hs⟩
    have hSelected : (stableIndicesEquiv keep i).val = (stableIndices keep)[slot.val] := by
      have he := stableIndicesEquiv_val keep i (stableIndices keep)[slot.val]
      rw [List.getD_eq_getElem _ _ i.isLt] at he
      exact he
    have hp := compressedStableTensor_pattern L R hl hr keep (tensorOccupiedColumns_iff label) i
    rw [hSelected] at hp
    exact congrArg (fun p => encode p bit) hp.symm
  · have hs' : ¬ slot.val < T.size := by rwa [hSize]
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hs), dite_eq_right hs']
    rfl

/-- The second output bank of a tensor merge is the stable basis of the same table. -/
theorem signTensorCompression_query {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]
    {l : X → I → SignType} {r : X → J → SignType} (L : CompressedSignTable l)
      (R : CompressedSignTable r)
    {left right q bound wp wq : ℕ} (hl : L.size ≤ left) (hr : R.size ≤ right)
    (h : left * right + 1 ≤ 2 ^ q) (hsize : Fintype.card X ≤ 2 ^ bound)
    (hbits : (left * right + bound) * (left * right) + 1 < 2 ^ q)
    (hGram : (left * right + (left * right + 2 * 0) + 1) * (left * right) + 1 < 2 ^ q)
    (b : Fin (left * right) → ℤ) (encode : (I ⊕ J → Fin 3) → Fin wq → Bool)
    (patterns : Fin (2 ^ q) → Fin wp → Bool) (slot : Fin (2 ^ q)) (bit : Fin wq) :
    let A := signTensorQueryMatrix hl hr (integerTernaryQueryMatrix L.query L.pattern)
      (integerTernaryQueryMatrix R.query R.pattern)
    let label := fun x => signTensorLabel hl hr (L.label x) (R.label x)
    let keep := tensorOccupiedColumns label
    let T := compressedSignTableOfStableTensor L R hl hr keep (tensorOccupiedColumns_iff label)
    let hm := (Nat.le_succ (left * right)).trans h
    let src := signCramerInputs (integerMatrixWord hm A) (paddedSignMoments b)
    let queries (i : Fin (2 ^ q)) (j : Fin wq) :=
      if hi : i.val < left * right then encode (signTensorSlice L.query R.query 0 ⟨i.val, hi⟩) j
      else false
    let dataP := (bitSource wp).packBlocks patterns
    let dataQ := (bitSource wq).packBlocks queries
    let k : Fin (2 ^ q * wq) := ⟨slot.val * wq + bit.val, block_address_lt slot bit⟩
    (∀ row, b row = ∑ x, A row (label x)) →
      (signTableCompression q (left * right) wp wq).circuit.eval (signTableCompressionInputs
        src dataP dataQ)
        ⟨2 ^ q * wp + k.val, Nat.add_lt_add_left k.isLt _⟩ =
      if hs : slot.val < T.size then encode (T.query ⟨slot.val, hs⟩) bit else false := by
  intro A label keep T hm src queries dataP dataQ k hMom
  let columns := (signCramerFlags q (left * right)).circuit.eval src
  have hColumns : columns = paddedIndexFlags keep := by
    funext i
    exact signTensorCramerFlags_fromTables L R hl hr h hsize hbits b i hMom
  have hKeep (j : Fin (left * right)) : keep j = true ↔ columns (j.castLE hm) = true := by
    rw [hColumns, paddedIndexFlags_castLE]
  let c := stableIndicesEquiv keep
  let c' := c.trans (Equiv.subtypeEquivRight hKeep)
  let A' := signTensorQueryMatrix hl hr (ternaryQueryMatrix L.query L.pattern)
    (ternaryQueryMatrix R.query R.pattern)
  let B := A'.submatrix id (Subtype.val ∘ c)
  let rows := stableQueryRowFlags B
  have hA' : A.map (Int.castRingHom ℚ) = A' := by
    change (signTensorQueryMatrix hl hr _ _).map (Int.castRingHom ℚ) = A'
    rw [map_signTensorQueryMatrix, map_integerTernaryQueryMatrix, map_integerTernaryQueryMatrix]
  have hB' : (A.map (Int.castRingHom ℚ)).submatrix id (Subtype.val ∘ c') = B := by
    rw [hA']
    rfl
  have hAbs : ∀ i j, (A i j).natAbs ≤ 2 ^ (0 : ℕ) :=
    signTensorQueryMatrix_natAbs_le hl hr _ _ (integerTernaryQueryMatrix_natAbs_le L.query
      L.pattern)
      (integerTernaryQueryMatrix_natAbs_le R.query R.pattern)
  have hRows : (signRowFlags q (left * right)).circuit.eval src = paddedIndexFlags rows := by
    funext i
    have he := signRowFlags_occupied h A b hAbs hGram i c'
    change (signRowFlags q (left * right)).circuit.eval src i = _
    refine he.trans ?_
    rw [paddedIndexFlags]
    by_cases hi : i.val < left * right
    · rw [dite_eq_left hi, dite_eq_left hi]
      apply Bool.eq_iff_iff.mpr
      simp only [rows, stableQueryRowFlags, decide_eq_true_eq]
      exact Iff.of_eq (congrArg (fun M : Matrix (Fin (left * right)) (Fin (stableIndices
        keep).length) ℚ =>
        retainQueryRow M ⟨i.val, hi⟩) hB')
    · rw [dite_eq_right hi, dite_eq_right hi]
  have hrRead := signTableCompression_queryAt (m := left * right) src patterns queries slot bit
  refine hrRead.trans ?_
  rw [hRows]
  change (((stableIndices (paddedIndexFlags rows))[slot.val]?).map (fun i => queries i
    bit)).getD false = _
  rw [stableIndices_paddedRead hm rows]
  have hPayload : ((fun i => queries i bit) ∘ Fin.castLE hm) =
      fun j => encode (signTensorSlice L.query R.query 0 j) bit := by
    funext j
    exact dite_eq_left j.isLt
  rw [hPayload]
  have hA : IsUnit A' := isUnit_signTensorQueryMatrix hl hr _ _ L.query_unit R.query_unit
  have hB : Function.Injective B.mulVec :=
    restrictQueryIndices_mulVec_injective A' (Matrix.mulVec_injective_iff_isUnit.mpr hA) keep c
  have hLen : (stableIndices rows).length = (stableIndices keep).length := stableQueryRows_length_eq
    B hB
  have hSize : T.size = (stableIndices rows).length :=
    (compressedSignTableOfStableTensor_size L R hl hr keep _).trans hLen.symm
  by_cases hs : slot.val < (stableIndices rows).length
  · have hs' : slot.val < T.size := by rwa [hSize]
    rw [List.getElem?_eq_getElem hs, Option.map_some, Option.getD_some, dite_eq_left hs']
    let i : Fin (stableIndices rows).length := ⟨slot.val, hs⟩
    let j : Fin (stableIndices keep).length := i.cast hLen
    have hSelected : (stableQueryRowsEquiv B i).val = (stableIndices rows)[slot.val] := by
      have he := stableIndicesEquiv_val rows i (stableIndices rows)[slot.val]
      rw [List.getD_eq_getElem _ _ i.isLt] at he
      exact he
    have hp := compressedSignTableOfStableTensor_query L R hl hr keep (tensorOccupiedColumns_iff
      label) j
    change T.query ⟨slot.val, hs'⟩ =
      signTensorSlice L.query R.query 0 (stableQueryRowsEquiv B i).val at hp
    rw [hSelected] at hp
    exact congrArg (fun p => encode p bit) hp.symm
  · have hs' : ¬ slot.val < T.size := by rwa [hSize]
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hs), dite_eq_right hs']
    rfl

end RelativizedClasses
