import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Guards

/-! # The endpoint metadata is the stable descending pivot list -/

namespace RelativizedClasses

open PolynomialSystems

/-- A padded rank contains no passing mask bits. -/
theorem sturmRankMask_padding {q : ℕ} (flags : Fin (2 ^ q) → Bool)
    (rank j : Fin (2 ^ q)) (hRank : (stableIndices flags).length ≤ rank.val) :
    (rankMatchingSchedule q).circuit.eval flags ⟨rank.val * 2 ^ q + j.val, block_address_lt rank j⟩
      = false := by
  rw [rankMatchingSchedule_eval]
  apply decide_eq_false
  rintro ⟨hEq, hp⟩
  have hList : (List.ofFn flags).filter id = (stableIndices flags).map flags := by
    rw [show List.ofFn flags = (List.ofFn id).map flags by rw [List.map_ofFn]; rfl, List.filter_map]
    rfl
  have hVal := prefixFlagCount_getD flags id j hp false
  change ((List.ofFn flags).filter id).getD (prefixFlagCount flags j) false = flags j at hVal
  rw [hEq, hList, List.getD_eq_default _ _ (by rw [List.length_map]; exact hRank), hp] at hVal
  exact Bool.false_ne_true hVal

/-- At each valid rank, the degree is the reverse of the corresponding stable index. -/
theorem sturmRankDegrees_read {N : ℕ} (flags : Fin N → Bool) (j : ℕ)
    (hj : j < (stableIndices flags).length) :
    (sturmRankDegrees flags).getD j 0 = ((stableIndices flags)[j]'hj).rev.val := by
  have h : j < (sturmRankDegrees flags).length := by
    simpa only [sturmRankDegrees, List.length_map] using hj
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_map (fun i : Fin N => i.rev.val) (l := stableIndices flags) (i := j) (h := h)

namespace SturmProjectionBranch

/-- Read the projected pivot flags from the degree frame. -/
def pivotFlags (B : SturmProjectionBranch) (S : LayerSchedule) (input : Fin S.literalCount → Bool) :
    Fin B.capacity → Bool :=
  let D := B.degreeFrame S
  sturmProjectedPivotFlags ((B.degreeWorker S).width + B.base) B.leftDegree B.columns
    (D.contents input D.depth)

/-- At the true degree tags, ranking the pivot flags recovers the specialized Sturm degree list. -/
theorem pivotFlags_spec {R : Type*} [CommRing R] (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0)
    (B : SturmProjectionBranch) (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (h : SturmEndpointSignReads f a b B.leftDegree B.rightDegree B.capacity B.columns
      (S.contents input S.depth) B.base) (hCap : (a.specialize f).natDegree < B.capacity)
    (hm : B.leftDegree = (a.specialize f).natDegree) (hn : B.rightDegree = (b.specialize
      f).natDegree) :
    sturmRankDegrees (B.pivotFlags S input) = sturmDegreeList (a.specialize f) (b.specialize
      f) := by
  have he := B.degreeFrame_signs f a b S input h
  unfold pivotFlags
  rw [hm, hn] at he
  rw [hm]
  exact sturmProjectedPivotFlags_spec f a b ha hb B.columns _ he hCap

/-- Each pivot-frame rank bit equals the rank-matching circuit evaluated on the projected pivot
flags. -/
theorem pivotFrame_rank (B : SturmProjectionBranch) (S : LayerSchedule) (input : Fin
    S.literalCount → Bool)
    (rank j : Fin B.capacity) :
    let P := B.pivotFrame S
    P.contents input P.depth (rank.val * B.capacity + j.val) =
      (rankMatchingSchedule B.q).circuit.eval (B.pivotFlags S input)
        ⟨rank.val * B.capacity + j.val, block_address_lt rank j⟩ := by
  intro P
  let D := B.degreeFrame S
  let R := B.pivotWorker S
  let seed := fun i : Fin D.width => D.contents input D.depth i.val
  let k : Fin R.resultCount := ⟨rank.val * B.capacity + j.val, block_address_lt rank j⟩
  refine (sturmCarryFrame_read D R (B.localWidth + 6) (B.pivotRetained S) input k).trans ?_
  have he := sturmProjectionPivotRanks_eval (S := bitSource D.width) (base := (B.degreeWorker
    S).width + B.base)
    (m := B.leftDegree) B.columns seed rank j
  dsimp only at he
  have hCopy := sturmCopySource_contents D input
  change (bitSource D.width).contents seed (bitSource D.width).depth = D.contents input
    D.depth at hCopy
  rw [hCopy] at he
  exact he

private theorem factorFrame_rank (B : SturmProjectionBranch) (S : LayerSchedule)
    (input : Fin S.literalCount → Bool) (rank j : Fin B.capacity) :
    let F := B.factorFrame S
    F.contents input F.depth ((B.factorWorker S).width + (rank.val * B.capacity + j.val)) =
      (rankMatchingSchedule B.q).circuit.eval (B.pivotFlags S input)
        ⟨rank.val * B.capacity + j.val, block_address_lt rank j⟩ := by
  intro F
  let P := B.pivotFrame S
  let W := B.factorWorker S
  let k : Fin (B.capacity * B.capacity + 6) :=
    ⟨rank.val * B.capacity + j.val, (block_address_lt rank j).trans_le (Nat.le_add_right _ _)⟩
  have hRead := sturmCarryFrame_retained P W (B.capacity * B.capacity + 6) (B.factorRetained
    S) input k
  rw [factorRetained, ite_eq_left (show k.val < B.capacity * B.capacity from block_address_lt
    rank j),
    AddressedGate.eval] at hRead
  exact hRead.trans (B.pivotFrame_rank S input rank j)

/-- For an active pivot the first metadata bit marks presence and the second records degree parity.
Both bits are false beyond the degree list. -/
theorem endpointMetadata_read (B : SturmProjectionBranch) (S : LayerSchedule)
    (input : Fin S.literalCount → Bool) (rank : Fin B.capacity) (bit : Fin 2) :
    let E := B.endpointFrame S
    let degrees := sturmRankDegrees (B.pivotFlags S input)
    E.contents input E.depth (rank.val * 2 + bit.val) =
      if rank.val < degrees.length then decide (bit.val = 0 ∨ (degrees.getD rank.val 0) % 2 = 1)
      else false := by
  intro E degrees
  let F := B.factorFrame S
  let M := B.metadataWorker S
  let seed := fun j : Fin F.width => F.contents input F.depth j.val
  let k : Fin M.resultCount := ⟨rank.val * 2 + bit.val, block_address_lt rank bit⟩
  refine (sturmCarryFrame_read F M (2 * B.capacity + 6) (B.metadataRetained S) input k).trans ?_
  let flags := B.pivotFlags S input
  have hLen : degrees.length = (stableIndices flags).length := List.length_map _
  have hRead (j : Fin B.capacity) :
      (bitSource F.width).contents seed (bitSource F.width).depth
        ((B.factorWorker S).width + (rank.val * B.capacity + j.val)) =
        (rankMatchingSchedule B.q).circuit.eval flags
          ⟨rank.val * B.capacity + j.val, block_address_lt rank j⟩ := by
    change (bitSource F.width).contents seed 0 _ = _
    rw [sturmCopySource_contents F input]
    exact factorFrame_rank B S input rank j
  by_cases hActive : rank.val < degrees.length
  · have hStable : rank.val < (stableIndices flags).length := hLen ▸ hActive
    let selected := (stableIndices flags)[rank.val]'hStable
    rw [ite_eq_left hActive, sturmRankDegrees_read flags rank.val hStable]
    exact sturmPivotMetadata_active (S := bitSource F.width) (base := (B.factorWorker S).width) seed
      rank selected bit
      (fun j => (hRead j).trans (sturmRankMask_active flags rank hStable j))
  · rw [ite_eq_right hActive]
    have hStable : (stableIndices flags).length ≤ rank.val := hLen ▸ Nat.le_of_not_gt hActive
    exact sturmPivotMetadata_padding (S := bitSource F.width) (base := (B.factorWorker S).width)
      seed rank bit
      (fun j => (hRead j).trans (sturmRankMask_padding flags rank j hStable))

end SturmProjectionBranch

end RelativizedClasses
