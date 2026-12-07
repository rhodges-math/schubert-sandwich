import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Lex
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.TensorReadout

/-! # The ordered physical tensor rank test is the full ternary rank test -/

namespace PolynomialSystems

open RelativizedClasses Matrix

variable {X : Type*} {m n left right c : ℕ}
variable {u : X → Fin m → SignType} {v : X → Fin n → SignType}

/-- On the occupied tensor columns, retaining a tensor query row is equivalent to the greedy rule on
its concatenated exponent vector. -/
theorem recoveryTensorRank_iff (L : CompressedSignTable u) (R : CompressedSignTable v)
    (hLexL : RecoveryLexTable L) (hLexR : RecoveryLexTable R)
    (hl : L.size ≤ left) (hr : R.size ≤ right)
    (cols : Fin c → Fin (left * right))
    (hCol : ∀ j, (signTensorPair (cols j)).1.val < L.size ∧ (signTensorPair (cols j)).2.val
      < R.size)
    (a : Fin L.size) (b : Fin R.size) :
    let A := signTensorQueryMatrix hl hr (ternaryQueryMatrix L.query L.pattern)
      (ternaryQueryMatrix R.query R.pattern)
    let B := A.submatrix id cols
    let joint := fun j => ternaryQueryAppend
      (L.pattern ⟨(signTensorPair (cols j)).1.val, (hCol j).1⟩)
      (R.pattern ⟨(signTensorPair (cols j)).2.val, (hCol j).2⟩)
    retainQueryRow B (signTensorLabel hl hr a b) ↔
      ternaryGreedyKeeps joint (ternaryQueryAppend (L.query a) (R.query b)) := by
  intro A B joint
  let P := fullLexTernaryQueryMatrix L.pattern
  let Q := fullLexTernaryQueryMatrix R.pattern
  let oL := FiniteOrdinal.tuple (FiniteOrdinal.fin 3) m
  let oR := FiniteOrdinal.tuple (FiniteOrdinal.fin 3) n
  let f : Fin L.size → Fin (3 ^ m) := fun j => oL.index (L.query j)
  let g : Fin R.size → Fin (3 ^ n) := fun j => oR.index (R.query j)
  let x := fun j => (⟨(signTensorPair (cols j)).1.val, (hCol j).1⟩ : Fin L.size)
  let y := fun j => (⟨(signTensorPair (cols j)).2.val, (hCol j).2⟩ : Fin R.size)
  let C := retainedTensorQueryMatrix P Q x y f g
  let embed := recoveryTensorRowEmbedding hl hr
  have hCols (j : Fin c) : signTensorLabel hl hr (x j) (y j) = cols j := by
    apply (signTensorPairEquiv left right).injective
    change (signTensorPairEquiv left right) ((signTensorPairEquiv left right).symm _) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hRead (row : Fin (L.size * R.size)) : B.row (embed row) = C.row row := by
    obtain ⟨pair, rfl⟩ := (finProdFinEquiv : Fin L.size × Fin R.size ≃ Fin (L.size *
      R.size)).surjective row
    have hEmbedded : embed (finProdFinEquiv pair) = signTensorLabel hl hr pair.1 pair.2 := by
      simp only [embed, recoveryTensorRowEmbedding, Equiv.symm_apply_apply]
    have hActive := signTensorLabel_active hl hr pair.1 pair.2
    funext j
    change A (embed (finProdFinEquiv pair)) (cols j) = _
    rw [hEmbedded, ← hCols j]
    unfold A
    rw [signTensorQueryMatrix_entry_label, dite_eq_left hActive]
    have hPair : signTensorPair (signTensorLabel hl hr pair.1 pair.2) =
        (pair.1.castLE hl, pair.2.castLE hr) := (signTensorPairEquiv left right).apply_symm_apply _
    simp only [C, retainedTensorQueryMatrix, Matrix.row, Matrix.of_apply, tensorQueryEvaluations,
      Equiv.symm_apply_apply, P, Q, fullLexTernaryQueryMatrix, f, g, oL, oR, hPair, Fin.val_castLE,
        ternaryQueryMatrix]
    change ternaryCharacter (L.query pair.1) (L.pattern (x j)) *
        ternaryCharacter (R.query pair.2) (R.pattern (y j)) =
      ternaryCharacter (oL.index.symm (oL.index (L.query pair.1))) (L.pattern (x j)) *
        ternaryCharacter (oR.index.symm (oR.index (R.query pair.2))) (R.pattern (y j))
    rw [oL.index.symm_apply_apply, oR.index.symm_apply_apply]
  have hZero (row : Fin (left * right)) (h : row ∉ Set.range embed) : B.row row = 0 := by
    have hn := (recoveryTensorRowEmbedding_range hl hr row).not.mp h
    funext j
    change A row (cols j) = 0
    rw [← hCols j]
    unfold A
    rw [signTensorQueryMatrix_entry_label, dite_eq_right hn]
  let z : Fin (L.size * R.size) := finProdFinEquiv (a, b)
  have hEmbed : embed z = signTensorLabel hl hr a b := by
    simp only [embed, z, recoveryTensorRowEmbedding, Equiv.symm_apply_apply]
  rw [← hEmbed, retainQueryRow_zeroPad B C embed (recoveryTensorRowEmbedding_strictMono hl
    hr) hRead hZero]
  have hC := retainedTensorQueryMatrix_retain_iff P Q x y f g hLexL.increasing hLexR.increasing
    hLexL.range hLexR.range (a, b)
  have hKeep := ternaryGreedyKeeps_append_iff L.pattern R.pattern x y (L.query a) (R.query b)
  refine hC.trans ?_
  change (tensorQueryEvaluations P Q x y (f a, g b) ∉
      Submodule.span ℚ (tensorQueryEvaluations P Q x y '' {s | tensorQueryEarlier s (f a, g b)})) ↔
    ternaryGreedyKeeps (fun j => ternaryQueryAppend (L.pattern (x j)) (R.pattern (y j)))
      (ternaryQueryAppend (L.query a) (R.query b))
  dsimp only at hKeep
  rw [hKeep]
  simp only [hLexL.query_kept a, hLexR.query_kept b, true_and]
  rw [tensorQuery_earlier_span_eq_retained P Q x y]

end PolynomialSystems
