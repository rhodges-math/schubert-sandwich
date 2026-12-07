import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Network.Workers

/-! # An indexed round reads exactly the result prefix of the preceding round -/

namespace RelativizedClasses

/-- Routing a frame into an active recovery circuit gives exactly the packed result of the
corresponding merge round. -/
theorem recoveryRoundWorker_prefix {q slots aux t c m D wordStart levels r : ℕ} (hr : r < levels)
    (S : LayerSchedule) (input : Fin S.literalCount → Bool) :
    let cols := 2 ^ (levels - (r + 1))
    let child := recoveryMergeFrameWidth q slots aux r
    let parent := recoveryMergeFrameWidth q slots aux (r + 1)
    let pair := recoveryNetworkPair q slots aux t c m D wordStart r
    let R := signMergeRound S pair child parent cols aux
    let W := recoveryRoundWorker q slots aux t c m D wordStart levels r
    let args : Fin W.literalCount → Bool := fun j => S.contents input S.depth j.val
    ∀ i : Fin W.resultCount, W.contents args W.depth i.val = R.contents input R.depth i.val := by
  intro cols child parent pair R W args i
  let conf := recoveryNetworkShape q slots aux t c m D wordStart levels
  let hWidth := conf.width r hr
  let hDepth := conf.depth r hr
  let hLiteral (j : Fin cols) := (conf.literalCount r hr j).trans
    (conf.literalCount r hr ⟨0, Nat.two_pow_pos _⟩).symm
  let prior := bitSource (cols * (2 * child) + aux)
  have hRetain (j : Fin cols) :
      (fun k : Fin (pair j.val).literalCount =>
        signMergePairArguments child cols (prior.contents args 0) j.val k.val) =
      fun k : Fin (pair j.val).literalCount =>
        signMergePairArguments child cols (S.contents input S.depth) j.val k.val := by
    funext k
    unfold signMergePairArguments
    by_cases h : k.val < 2 * child
    · rw [ite_eq_left h, ite_eq_left h]
      let i : Fin prior.literalCount := ⟨j.val * (2 * child) + k.val,
        (block_address_lt j (⟨k.val, h⟩ : Fin (2 * child))).trans_le (Nat.le_add_right _ _)⟩
      exact bitSource_contents args i
    · rw [ite_eq_right h, ite_eq_right h]
      have hK := k.isLt.trans_le (conf.literalCount r hr j).le
      change k.val < 2 * child + aux at hK
      let i : Fin prior.literalCount := ⟨cols * (2 * child) + (k.val - 2 * child), by
        change _ < cols * (2 * child) + aux
        omega⟩
      exact bitSource_contents args i
  by_cases h : i.val < cols * parent
  · obtain ⟨j, b, hi⟩ := exists_block_address (⟨i.val, h⟩ : Fin (cols * parent))
    change i.val = j.val * parent + b.val at hi
    rw [hi]
    have hw := signMergeRound_read (source := prior) (child := child) (aux := aux) hWidth hDepth
      hLiteral args j (conf.resultCount r hr j) b
    have hs := signMergeRound_read (source := S) (child := child) (aux := aux) hWidth hDepth
      hLiteral input j (conf.resultCount r hr j) b
    refine hw.trans ?_
    rw [hRetain j]
    exact hs.symm
  · have hI : i.val < cols * parent + aux := i.isLt
    let b : Fin aux := ⟨i.val - cols * parent, by omega⟩
    have he : i.val = cols * parent + b.val := by dsimp only [b]; omega
    rw [he]
    refine (signMergeRound_aux (source := prior) (pair := pair) (child := child) (parent := parent)
      (count := cols) args b).trans ?_
    have hCopy := bitSource_contents args
      (⟨cols * (2 * child) + b.val, Nat.add_lt_add_left b.isLt _⟩ : Fin prior.literalCount)
    exact hCopy.trans (signMergeRound_aux (source := S) (pair := pair) (child := child)
      (parent := parent)
      (count := cols) input b).symm

end RelativizedClasses
