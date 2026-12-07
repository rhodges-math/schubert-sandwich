import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.StablePair
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Layout
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.PackedAppend
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.LexMerge

/-! # Stable tensor compaction emits the next pair of packed row banks -/

namespace RelativizedClasses

open PolynomialSystems

private theorem recoveryTensorSlice_active {A I J : Type*} {l r cap : ℕ}
    (p : Fin l → I → A) (e : Fin r → J → A) (zero : A) (slot : Fin (cap * cap))
    (h : (signTensorPair slot).1.val < l ∧ (signTensorPair slot).2.val < r) :
    signTensorSlice p e zero slot =
      Sum.elim (p ⟨(signTensorPair slot).1.val, h.1⟩) (e ⟨(signTensorPair slot).2.val, h.2⟩) := by
  funext j
  cases j with
  | inl j => simp only [signTensorSlice, Sum.elim_inl, dite_eq_left h.1]
  | inr j => simp only [signTensorSlice, Sum.elim_inr, dite_eq_left h.2]

variable {X : Type*} [Fintype X] {k : ℕ}

/-- The physical tensor-pair output reads the merged patterns and query exponents from valid packed
child data and moments. -/
theorem recoveryTensorPairPacked_read {u v : X → Fin (2 ^ k) → SignType}
    (left : CompressedSignTable u) (right : CompressedSignTable v)
    {q slots aux : ℕ} (hl : left.size ≤ slots) (hr : right.size ≤ slots)
    (M : LayerSchedule) (route : ℕ → AddressedGate)
    (input : Fin (recoveryPairLayout q k slots aux).seed.literalCount → Bool)
    (hL : RecoveryChildPacked ((recoveryPairLayout q k slots aux).seed.contents input 0) 0 slots
      left.pattern left.query)
    (hR : RecoveryChildPacked ((recoveryPairLayout q k slots aux).seed.contents input 0)
      (recoveryPairLayout q k slots aux).childWidth slots right.pattern right.query)
    (hM : (recoveryPairLayout q k slots aux).momentWidth ≤ M.width)
    (hSlots : slots ≤ 2 ^ q) {bound : ℕ} (hSize : Fintype.card X ≤ 2 ^ bound)
    (h : slots * slots + 1 ≤ 2 ^ q)
    (hBits : (slots * slots + bound) * (slots * slots) + 1 < 2 ^ q)
    (hGram : (slots * slots + (slots * slots + 2 * 0) + 1) * (slots * slots) + 1 < 2 ^ q)
    (b : Fin (slots * slots) → ℤ) :
    let L := recoveryPairLayout q k slots aux
    let A := signTensorQueryMatrix hl hr (integerTernaryQueryMatrix left.query left.pattern)
      (integerTernaryQueryMatrix right.query right.pattern)
    let label := fun x => signTensorLabel hl hr (left.label x) (right.label x)
    let T := recoveryMergedTable left right hl hr
    let C := signMergePairSchedule L M route
    (∀ row, b row = ∑ x, A row (label x)) →
    (∀ i : Fin L.momentWidth, signMergePairMomentRead L M route input i.val =
      signCramerInputs (integerMatrixWord ((Nat.le_succ (slots * slots)).trans h) A)
        (paddedSignMoments b) i) →
    RecoveryChildPacked (C.contents input C.depth) 0 slots T.pattern T.query := by
  intro L A label T C hMom hRead
  let sp := recoveryVectorCode (k := 2 ^ k) recoverySignCode
  let eq := recoveryVectorCode (k := 2 ^ k) recoveryExponentCode
  let p := signMergeTensorEncoding sp sp
  let z := signMergeTensorEncoding eq eq
  have hPattern (i : Fin (2 ^ q)) (hi : i.val < slots * slots)
      (ha : (signTensorPair (⟨i.val, hi⟩ : Fin (slots * slots))).1.val < left.size ∧
        (signTensorPair (⟨i.val, hi⟩ : Fin (slots * slots))).2.val < right.size) :
      signMergePairPatternRows L input i = signMergeCandidateRows (left := slots) (right :=
        slots) left.pattern right.pattern .zero p i := by
    funext bit
    let slot : Fin (slots * slots) := ⟨i.val, hi⟩
    let a := (signTensorPair slot).1
    let b := (signTensorPair slot).2
    unfold signMergeCandidateRows
    rw [dite_eq_left hi]
    refine Eq.trans ?_ (congrArg (fun out => p out bit) (recoveryTensorSlice_active left.pattern
      right.pattern .zero slot ha)).symm
    apply signMergePairPatternRows_active L input sp sp
      (left.pattern ⟨a.val, ha.1⟩) (right.pattern ⟨b.val, ha.2⟩) i hi bit
    · intro j
      have he := hL.pattern a j
      rw [dite_eq_left ha.1] at he
      change L.seed.contents input 0 (0 + a.val * (L.patternBits + 1) + j.val) =
        signMergeActivePayload sp (left.pattern ⟨a.val, ha.1⟩) j at he
      change L.seed.contents input 0 (a.val * (L.patternBits + 1) + j.val) =
        signMergeActivePayload sp (left.pattern ⟨a.val, ha.1⟩) j
      simp only [Nat.zero_add] at he ⊢
      exact he
    · intro j
      have he := hR.pattern b j
      rw [dite_eq_left ha.2] at he
      change L.seed.contents input 0 (L.childWidth + b.val * (L.patternBits + 1) + j.val) =
        signMergeActivePayload sp (right.pattern ⟨b.val, ha.2⟩) j at he
      change L.seed.contents input 0 (L.childWidth + (b.val * (L.patternBits + 1) + j.val)) =
        signMergeActivePayload sp (right.pattern ⟨b.val, ha.2⟩) j
      simp only [Nat.add_assoc] at he ⊢
      exact he
  have hQuery (i : Fin (2 ^ q)) (hi : i.val < slots * slots)
      (ha : (signTensorPair (⟨i.val, hi⟩ : Fin (slots * slots))).1.val < left.size ∧
        (signTensorPair (⟨i.val, hi⟩ : Fin (slots * slots))).2.val < right.size) :
      signMergePairQueryRows L input i = signMergeCandidateRows (left := slots) (right :=
        slots) left.query right.query 0 z i := by
    funext bit
    let slot : Fin (slots * slots) := ⟨i.val, hi⟩
    let a := (signTensorPair slot).1
    let b := (signTensorPair slot).2
    unfold signMergeCandidateRows
    rw [dite_eq_left hi]
    refine Eq.trans ?_ (congrArg (fun out => z out bit) (recoveryTensorSlice_active left.query
      right.query 0 slot ha)).symm
    apply signMergePairQueryRows_active L input eq eq
      (left.query ⟨a.val, ha.1⟩) (right.query ⟨b.val, ha.2⟩) i hi bit
    · intro j
      have he := hL.query a j
      rw [dite_eq_left ha.1] at he
      change L.seed.contents input 0 (0 + L.patternWidth + a.val * (L.queryBits + 1) + j.val) =
        signMergeActivePayload eq (left.query ⟨a.val, ha.1⟩) j at he
      change L.seed.contents input 0 (L.patternWidth + (a.val * (L.queryBits + 1) + j.val)) =
        signMergeActivePayload eq (left.query ⟨a.val, ha.1⟩) j
      simp only [Nat.zero_add, Nat.add_assoc] at he ⊢
      exact he
    · intro j
      have he := hR.query b j
      rw [dite_eq_left ha.2] at he
      change L.seed.contents input 0 (L.childWidth + L.patternWidth + b.val * (L.queryBits
        + 1) + j.val) =
        signMergeActivePayload eq (right.query ⟨b.val, ha.2⟩) j at he
      change L.seed.contents input 0 (L.patternWidth + L.childWidth + (b.val * (L.queryBits
        + 1) + j.val)) =
        signMergeActivePayload eq (right.query ⟨b.val, ha.2⟩) j
      simp only [Nat.add_assoc, Nat.add_comm L.childWidth L.patternWidth] at he ⊢
      exact he
  obtain ⟨hPat, hPow⟩ := signMergePairStable_read left right L M route input hM hSlots hl hr
    hSize h hBits hGram b p z hMom hRead (fun i ⟨hi, ha⟩ => hPattern i hi ha)
    (fun i ⟨hi, ha⟩ => hQuery i hi ha)
  let U := compressedSignTableOfStableTensor left right hl hr (tensorOccupiedColumns label)
    (tensorOccupiedColumns_iff label)
  have hStride : L.parentPatternBits = (2 ^ k + 2 ^ k) * 2 + 1 := by
    change 2 ^ k * 2 + 2 ^ k * 2 + 1 = _
    rw [Nat.add_mul]
  have hSizeEq : U.size = T.size := rfl
  constructor
  · intro row bit
    let j : Fin L.parentPatternBits := bit.cast hStride.symm
    let address : Fin C.resultCount := ⟨row.val * L.parentPatternBits + j.val,
      (block_address_lt row j).trans_le (Nat.le_add_right _ _)⟩
    rw [Nat.zero_add]
    change C.contents input C.depth (row.val * ((2 ^ k + 2 ^ k) * 2 + 1) + bit.val) = _
    have hAddress : row.val * ((2 ^ k + 2 ^ k) * 2 + 1) + bit.val = address.val := by
      change row.val * ((2 ^ k + 2 ^ k) * 2 + 1) + bit.val = row.val * L.parentPatternBits + bit.val
      rw [hStride]
    have hOut : C.contents input C.depth address.val =
        (if hi : row.val < U.size then p (U.pattern ⟨row.val, hi⟩) j else false) :=
      (C.eval_eq_contents input address).symm.trans (hPat row j)
    rw [hAddress]
    refine hOut.trans ?_
    by_cases hRow : row.val < U.size
    · rw [dite_eq_left hRow, dite_eq_left (hSizeEq ▸ hRow)]
      have hEnc := recoveryTensorEncoding_vector recoverySignCode
        (U.pattern ⟨row.val, hRow⟩ ∘ Sum.inl) (U.pattern ⟨row.val, hRow⟩ ∘ Sum.inr) j
      have hSum : Sum.elim (U.pattern ⟨row.val, hRow⟩ ∘ Sum.inl)
        (U.pattern ⟨row.val, hRow⟩ ∘ Sum.inr) = U.pattern ⟨row.val, hRow⟩ := by
        funext x; cases x <;> rfl
      simp only [ternaryQueryAppend, hSum] at hEnc
      exact hEnc
    · rw [dite_eq_right hRow, dite_eq_right (hSizeEq ▸ hRow)]
  · intro row bit
    have hStrideQ : L.parentQueryBits = (2 ^ k + 2 ^ k) * 2 + 1 := hStride
    let j : Fin L.parentQueryBits := bit.cast hStrideQ.symm
    let address : Fin C.resultCount := ⟨slots * L.parentPatternBits + (row.val * L.parentQueryBits
      + j.val),
      Nat.add_lt_add_left (block_address_lt row j) _⟩
    rw [Nat.zero_add]
    change C.contents input C.depth
      (slots * ((2 ^ k + 2 ^ k) * 2 + 1) + row.val * ((2 ^ k + 2 ^ k) * 2 + 1) + bit.val) = _
    have hAddress : slots * ((2 ^ k + 2 ^ k) * 2 + 1) + row.val * ((2 ^ k + 2 ^ k) * 2 + 1) +
      bit.val = address.val := by
      change slots * ((2 ^ k + 2 ^ k) * 2 + 1) + row.val * ((2 ^ k + 2 ^ k) * 2 + 1) + bit.val =
        slots * L.parentPatternBits + (row.val * L.parentQueryBits + bit.val)
      rw [hStride, hStrideQ, Nat.add_assoc]
    have hOut : C.contents input C.depth address.val =
        (if hi : row.val < U.size then z (U.query ⟨row.val, hi⟩) j else false) :=
      (C.eval_eq_contents input address).symm.trans (hPow row j)
    rw [hAddress]
    refine hOut.trans ?_
    by_cases hRow : row.val < U.size
    · rw [dite_eq_left hRow, dite_eq_left (hSizeEq ▸ hRow)]
      have hEnc := recoveryTensorEncoding_vector recoveryExponentCode
        (U.query ⟨row.val, hRow⟩ ∘ Sum.inl) (U.query ⟨row.val, hRow⟩ ∘ Sum.inr) j
      have hSum : Sum.elim (U.query ⟨row.val, hRow⟩ ∘ Sum.inl)
        (U.query ⟨row.val, hRow⟩ ∘ Sum.inr) = U.query ⟨row.val, hRow⟩ := by
        funext x; cases x <;> rfl
      simp only [ternaryQueryAppend, hSum] at hEnc
      exact hEnc
    · rw [dite_eq_right hRow, dite_eq_right (hSizeEq ▸ hRow)]

end RelativizedClasses
