import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.CandidateFlags
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.EncodedRows

/-! # Read the exact compressed tensor table at a physical pair's output -/

namespace RelativizedClasses

open PolynomialSystems

/-- Encode all available tensor slots and use zeros beyond the tensor square. -/
def signMergeCandidateRows {A I J : Type*} {l r left right q w : ℕ}
    (p : Fin l → I → A) (s : Fin r → J → A) (default : A) (encode : (I ⊕ J → A) → Fin w → Bool)
    (i : Fin (2 ^ q)) (b : Fin w) : Bool :=
  if hi : i.val < left * right then encode (signTensorSlice p s default ⟨i.val, hi⟩) b else false

/-- Correct moment words and correct active child encodings suffice for the clipped pair output. -/
theorem signMergePairStable_read {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]
    {l : X → I → SignType} {r : X → J → SignType} (L : CompressedSignTable l)
      (R : CompressedSignTable r)
    (T : SignMergePairLayout) (M : LayerSchedule) (route : ℕ → AddressedGate)
    (input : Fin T.seed.literalCount → Bool) (hM : T.momentWidth ≤ M.width) (hs : T.slots ≤ 2 ^ T.q)
    (hl : L.size ≤ T.slots) (hr : R.size ≤ T.slots) {bound : ℕ}
    (hSize : Fintype.card X ≤ 2 ^ bound) (h : T.slots * T.slots + 1 ≤ 2 ^ T.q)
    (hBits : (T.slots * T.slots + bound) * (T.slots * T.slots) + 1 < 2 ^ T.q)
    (hGram : (T.slots * T.slots + (T.slots * T.slots + 2 * 0) + 1) * (T.slots * T.slots) +
      1 < 2 ^ T.q)
    (b : Fin (T.slots * T.slots) → ℤ)
    (p : (I ⊕ J → SignType) → Fin T.parentPatternBits → Bool)
    (s : (I ⊕ J → Fin 3) → Fin T.parentQueryBits → Bool) :
    let A := signTensorQueryMatrix hl hr (integerTernaryQueryMatrix L.query L.pattern)
      (integerTernaryQueryMatrix R.query R.pattern)
    let label := fun x => signTensorLabel hl hr (L.label x) (R.label x)
    let keep := tensorOccupiedColumns label
    let table := compressedSignTableOfStableTensor L R hl hr keep (tensorOccupiedColumns_iff label)
    let hm := (Nat.le_succ (T.slots * T.slots)).trans h
    let src := signCramerInputs (integerMatrixWord hm A) (paddedSignMoments b)
    let P := signMergeCandidateRows (left := T.slots) (right := T.slots) (q := T.q) L.pattern
      R.pattern .zero p
    let Q := signMergeCandidateRows (left := T.slots) (right := T.slots) (q := T.q) L.query
      R.query 0 s
    let active (i : Fin (2 ^ T.q)) := ∃ hi : i.val < T.slots * T.slots,
      (signTensorPair (⟨i.val, hi⟩ : Fin (T.slots * T.slots))).1.val < L.size ∧
        (signTensorPair (⟨i.val, hi⟩ : Fin (T.slots * T.slots))).2.val < R.size
    (∀ row, b row = ∑ x, A row (label x)) →
    (∀ i : Fin T.momentWidth, signMergePairMomentRead T M route input i.val = src i) →
    (∀ i, active i → signMergePairPatternRows T input i = P i) →
    (∀ i, active i → signMergePairQueryRows T input i = Q i) →
    (∀ (i : Fin T.slots) (j : Fin T.parentPatternBits),
      (signMergePairSchedule T M route).circuit.eval input
        ⟨i.val * T.parentPatternBits + j.val, (block_address_lt i j).trans_le (Nat.le_add_right
          _ _)⟩ =
      if hi : i.val < table.size then p (table.pattern ⟨i.val, hi⟩) j else false) ∧
    (∀ (i : Fin T.slots) (j : Fin T.parentQueryBits),
      (signMergePairSchedule T M route).circuit.eval input
        ⟨T.slots * T.parentPatternBits + (i.val * T.parentQueryBits + j.val),
          Nat.add_lt_add_left (block_address_lt i j) _⟩ =
      if hi : i.val < table.size then s (table.query ⟨i.val, hi⟩) j else false) := by
  intro A label keep table hm src P Q active hMom hSrc hP hQ
  obtain ⟨hCols, hRows⟩ := signTensorCompression_candidate_active L R hl hr h hSize hBits
    hGram b hMom
  let actualP := signMergePairPatternRows T input
  let actualQ := signMergePairQueryRows T input
  have hInput : signMergePairCompressionBits T M route input =
      signTableCompressionInputs src ((bitSource T.parentPatternBits).packBlocks actualP)
        ((bitSource T.parentQueryBits).packBlocks actualQ) := by
    rw [signMergePairCompressionInput_rows, funext hSrc]
  constructor
  · intro i j
    let slot := i.castLE hs
    have hPhysical := signMergePairSchedule_pattern T M route input hM hs i j
    rw [hInput] at hPhysical
    refine hPhysical.trans ?_
    have he := signTableCompression_patternAt_congr (m := T.slots * T.slots) src actualP P
      actualQ slot j
      (fun k hk => congrFun (hP k (hCols k hk)) j)
    exact he.trans (signTensorCompression_pattern L R hl hr h hSize hBits b p actualQ slot j hMom)
  · intro i j
    let slot := i.castLE hs
    have hPhysical := signMergePairSchedule_query T M route input hM hs i j
    rw [hInput] at hPhysical
    refine hPhysical.trans ?_
    have he := signTableCompression_queryAt_congr (m := T.slots * T.slots) src actualP
      actualQ Q slot j
      (fun k hk => congrFun (hQ k (hRows k hk)) j)
    exact he.trans (signTensorCompression_query L R hl hr h hSize hBits hGram b s actualP
      slot j hMom)

end RelativizedClasses
