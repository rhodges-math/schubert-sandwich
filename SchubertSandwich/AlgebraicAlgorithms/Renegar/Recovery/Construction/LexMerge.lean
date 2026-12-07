import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.LexRank

/-! # Stable tensor compression returns the lexicographic basis of its realized signs -/

namespace PolynomialSystems

open RelativizedClasses Matrix

variable {X : Type*} {m n left right : ℕ}
variable {u : X → Fin m → SignType} {v : X → Fin n → SignType}

/-- The mathematical table is the same ordered physical subsystem with numbered coordinates. -/
noncomputable def recoveryMergedTable (L : CompressedSignTable u) (R : CompressedSignTable v)
    (hl : L.size ≤ left) (hr : R.size ≤ right) :
    CompressedSignTable (fun x => ternaryQueryAppend (u x) (v x)) :=
  let label := fun x => signTensorLabel hl hr (L.label x) (R.label x)
  let keep := tensorOccupiedColumns label
  (compressedSignTableOfStableTensor L R hl hr keep (tensorOccupiedColumns_iff
    label)).recoveryReindex
    (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).symm

private theorem recoveryQuery_split {m n : ℕ} (w : Fin (m + n) → Fin 3) :
    ternaryQueryAppend (w ∘ Fin.castAdd n) (w ∘ Fin.natAdd m) = w := by
  funext j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).surjective j
  cases i <;> simp [ternaryQueryAppend]

/-- Merging two lexicographic recovery tables yields a table satisfying the same lexicographic
certificate. -/
theorem recoveryMergedTable_lex (L : CompressedSignTable u) (R : CompressedSignTable v)
    (hL : RecoveryLexTable L) (hR : RecoveryLexTable R)
    (hl : L.size ≤ left) (hr : R.size ≤ right) :
    RecoveryLexTable (recoveryMergedTable L R hl hr) := by
  let A := signTensorQueryMatrix hl hr (ternaryQueryMatrix L.query L.pattern)
    (ternaryQueryMatrix R.query R.pattern)
  let label := fun x => signTensorLabel hl hr (L.label x) (R.label x)
  let keep := tensorOccupiedColumns label
  let c := stableIndicesEquiv keep
  let B := A.submatrix id (Subtype.val ∘ c)
  let T := recoveryMergedTable L R hl hr
  have hA : IsUnit A := isUnit_signTensorQueryMatrix hl hr _ _ L.query_unit R.query_unit
  have hB := restrictQueryIndices_mulVec_injective A (Matrix.mulVec_injective_iff_isUnit.mpr
    hA) keep c
  let len := stableQueryRows_length_eq B hB
  let e := (finCongr len.symm).trans (stableQueryRowsEquiv B)
  have hCol (j : Fin T.size) :
      (signTensorPair (c j).val).1.val < L.size ∧ (signTensorPair (c j).val).2.val < R.size := by
    obtain ⟨x, hx⟩ := (tensorOccupiedColumns_iff label (c j).val).mp (c j).property
    rw [← hx]
    exact signTensorLabel_active hl hr (L.label x) (R.label x)
  have hPat : T.pattern = fun j => ternaryQueryAppend
      (L.pattern ⟨(signTensorPair (c j).val).1.val, (hCol j).1⟩)
      (R.pattern ⟨(signTensorPair (c j).val).2.val, (hCol j).2⟩) := by
    funext j
    change (signTensorSlice L.pattern R.pattern .zero (c j).val) ∘
      (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).symm = _
    simp only [signTensorSlice, (hCol j).1, (hCol j).2, dite_true, ternaryQueryAppend]
  let row (i : Fin T.size) := (e i).val
  have hActive (i : Fin T.size) :
      (signTensorPair (row i)).1.val < L.size ∧ (signTensorPair (row i)).2.val < R.size :=
    stableTensorRetainedRow_active L R hl hr keep (tensorOccupiedColumns_iff label) c (row i)
      (e i).property
  let l (i : Fin T.size) : Fin L.size := ⟨(signTensorPair (row i)).1.val, (hActive i).1⟩
  let r (i : Fin T.size) : Fin R.size := ⟨(signTensorPair (row i)).2.val, (hActive i).2⟩
  have hQuery (i : Fin T.size) : T.query i = ternaryQueryAppend (L.query (l i)) (R.query
    (r i)) := by
    change (signTensorSlice L.query R.query 0 (row i)) ∘
      (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).symm = _
    simp only [signTensorSlice, (hActive i).1, (hActive i).2, dite_true, l, r, ternaryQueryAppend]
  have hLabel (a : Fin L.size) (b : Fin R.size) :
      signTensorPair (signTensorLabel hl hr a b) = (a.castLE hl, b.castLE hr) :=
    (signTensorPairEquiv left right).apply_symm_apply _
  have hRow (i : Fin T.size) : signTensorLabel hl hr (l i) (r i) = row i := by
    apply (signTensorPairEquiv left right).injective
    exact hLabel (l i) (r i)
  have hRank (a : Fin L.size) (b : Fin R.size) :
      retainQueryRow B (signTensorLabel hl hr a b) ↔
        ternaryGreedyKeeps T.pattern (ternaryQueryAppend (L.query a) (R.query b)) := by
    rw [hPat]
    exact recoveryTensorRank_iff L R hL hR hl hr (Subtype.val ∘ c) hCol a b
  let o := FiniteOrdinal.tuple (FiniteOrdinal.fin 3) (m + n)
  constructor
  · intro i j hij
    have hlt : row i < row j :=
      stableQueryRows_val_strictMono B (show i.cast len.symm < j.cast len.symm from hij)
    have hp (k : Fin T.size) : (row k).val = (l k).val * right + (r k).val := by
      rw [← hRow]
      rfl
    have hPhysical := (tensorQueryEarlier_iff_radix_lt ((l i).castLE hl, (r i).castLE hr)
      ((l j).castLE hl, (r j).castLE hr)).mpr (by
      change (row i).val < (row j).val at hlt
      rwa [hp, hp] at hlt)
    have hPair : tensorQueryEarlier (l i, r i) (l j, r j) := by
      rcases hPhysical with h | ⟨he, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨Fin.ext (congrArg (fun a : Fin left => a.val) he), h⟩
    let f (a : Fin L.size) := (FiniteOrdinal.tuple (FiniteOrdinal.fin 3) m).index (L.query a)
    let g (b : Fin R.size) := (FiniteOrdinal.tuple (FiniteOrdinal.fin 3) n).index (R.query b)
    have hOrdered : tensorQueryEarlier (f (l i), g (r i)) (f (l j), g (r j)) := by
      rcases hPair with h | ⟨he, h⟩
      · exact Or.inl (hL.increasing h)
      · exact Or.inr ⟨congrArg f he, hR.increasing h⟩
    change (o.index (T.query i)).val < (o.index (T.query j)).val
    simp only [o, hQuery i, hQuery j, ternaryQueryOrdinal_append]
    exact (tensorQueryEarlier_iff_radix_lt _ _).mp hOrdered
  · intro i
    let w := o.index.symm i
    have hwi : o.index w = i := o.index.apply_symm_apply i
    change retainQueryRow (fullLexTernaryQueryMatrix T.pattern) i ↔ ∃ j, o.index (T.query j) = i
    rw [← hwi]
    refine (fullLexTernaryQueryMatrix_retain_iff T.pattern w).trans ?_
    constructor
    · intro hw
      let wl := w ∘ Fin.castAdd n
      let wr := w ∘ Fin.natAdd m
      have hSplit : ternaryQueryAppend wl wr = w := recoveryQuery_split w
      have hG := (ternaryGreedyKeeps_append_iff L.pattern R.pattern
        (fun j => ⟨(signTensorPair (c j).val).1.val, (hCol j).1⟩)
        (fun j => ⟨(signTensorPair (c j).val).2.val, (hCol j).2⟩) wl wr)
      have hG' : ternaryGreedyKeeps (fun j => ternaryQueryAppend
          (L.pattern ⟨(signTensorPair (c j).val).1.val, (hCol j).1⟩)
          (R.pattern ⟨(signTensorPair (c j).val).2.val, (hCol j).2⟩))
        (ternaryQueryAppend wl wr) := by rwa [← hPat, hSplit]
      have hh := hG.mp hG'
      obtain ⟨a, ha⟩ := (hL.query_exists wl).mp hh.1
      obtain ⟨b, hb⟩ := (hR.query_exists wr).mp hh.2.1
      have hj : retainQueryRow B (signTensorLabel hl hr a b) :=
        (hRank a b).mpr (by simpa only [ha, hb, hSplit] using hw)
      let j : Fin T.size := e.symm ⟨_, hj⟩
      have he : row j = signTensorLabel hl hr a b := congrArg Subtype.val (e.apply_symm_apply _)
      have hh : (l j, r j) = (a, b) := by
        have hp := congrArg signTensorPair he
        rw [hLabel] at hp
        exact Prod.ext (Fin.ext (congrArg (fun z : Fin left × Fin right => z.1.val) hp))
          (Fin.ext (congrArg (fun z : Fin left × Fin right => z.2.val) hp))
      refine ⟨j, ?_⟩
      have hLeft : l j = a := congrArg Prod.fst hh
      have hRight : r j = b := congrArg Prod.snd hh
      rw [hQuery, hLeft, hRight, ha, hb, hSplit]
    · rintro ⟨j, hj⟩
      have hj' : T.query j = w := o.index.injective hj
      rw [← hj', hQuery]
      exact (hRank (l j) (r j)).mp (by rw [hRow]; exact (e j).property)

end PolynomialSystems
