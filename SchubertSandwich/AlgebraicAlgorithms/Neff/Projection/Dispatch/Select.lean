import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Dispatch.Core

/-! # Recover the unique matching arm in the bounded parallel dispatcher -/

namespace RelativizedClasses

/-- A fresh source with every terminal register reproduces the same address reads. -/
theorem neffProjectionDispatch_sourceContents (source : LayerSchedule)
    (input : Fin source.literalCount → Bool) :
    (bitSource source.width).contents (fun i => source.contents input source.depth i.val) 0 =
      source.contents input source.depth := by
  funext i
  by_cases hi : i < source.width
  · exact bitSource_contents _ ⟨i, hi⟩
  · exact (contents_zero_outside (bitSource source.width) _ 0 i hi).trans
      (contents_zero_outside source input source.depth i hi).symm

/-- The row-major index stores the raw degree first and the normalized degree second. -/
def neffProjectionDispatchIndex {e : ℕ} (degree normalized : Fin (2 ^ e)) : Fin (2 ^ (e + e)) :=
  ⟨degree.val * 2 ^ e + normalized.val, (pow_add 2 e e).symm ▸ block_address_lt degree normalized⟩

private theorem dispatchIndex_unique {e : ℕ} (degree normalized : Fin (2 ^ e))
    (index : Fin (2 ^ (e + e))) (hDegree : index.val / 2 ^ e = degree.val)
    (hNormalized : index.val % 2 ^ e = normalized.val) :
    index = neffProjectionDispatchIndex degree normalized := by
  apply Fin.ext
  have h := Nat.div_add_mod index.val (2 ^ e)
  rw [Nat.mul_comm (2 ^ e), hDegree, hNormalized] at h
  exact h.symm

private theorem dispatchWorker_eq {sourceWidth : ℕ} {wordExponent : List Bool → ℕ}
    {family : List Bool → LayerSchedule} {e q cap width precision workspace clock : ℕ}
    (ports : NeffProjectionPorts) (i : ℕ) (input : Fin sourceWidth → Bool)
    (bit : Fin (neffProjectionDispatchOutputWidth q cap)) :
    let W := neffProjectionDispatchWorker sourceWidth wordExponent family e q cap width precision
      workspace clock ports i
    let A := neffProjectionDispatchArm sourceWidth wordExponent family e q cap width precision
      ports i
    W.circuit.eval input bit = A.contents input A.depth bit.val := by
  intro W A
  let B := A.zeroExtend (max A.width workspace) (le_max_left _ _)
  rw [LayerSchedule.eval_eq_contents]
  change (B.holdResults (clock - A.depth)).contents input
    (B.depth + (clock - A.depth)) bit.val = _
  rw [LayerSchedule.contents_holdResults B (clock - A.depth) input bit _ le_rfl]
  exact congrFun (A.contents_zeroExtend _ _ input A.depth) bit.val

private theorem dispatchWorker_selected {sourceWidth : ℕ} {wordExponent : List Bool → ℕ}
    {family : List Bool → LayerSchedule} {e q cap width precision workspace clock : ℕ}
    (ports : NeffProjectionPorts) (input : Fin sourceWidth → Bool)
    (degree normalized : Fin (2 ^ e)) (hd : degree.val ≤ cap) (hn : normalized.val ≤ cap)
    (hCap : cap < 2 ^ (2 ^ q))
    (hObserved : NeffProjectionObservedDegrees q ports ((bitSource sourceWidth).contents input 0)
      degree.val normalized.val) (i : Fin (2 ^ (e + e)))
    (bit : Fin (neffProjectionDispatchOutputWidth q cap)) :
    let W := neffProjectionDispatchWorker sourceWidth wordExponent family e q cap width precision
      workspace clock ports i.val
    let right := neffProjectionSplitRun (bitSource sourceWidth) wordExponent family q degree.val
      normalized.val width precision ports.numerator ports.stride ports.denominator
    W.circuit.eval input bit = if i = neffProjectionDispatchIndex degree normalized then
      (if bit.val < right.resultCount then right.contents input right.depth bit.val else false)
      else false := by
  intro W right
  let raw := i.val / 2 ^ e
  let factor := i.val % 2 ^ e
  let arm := neffProjectionSplitRun (bitSource sourceWidth) wordExponent family q (min raw cap)
    (min factor cap) width precision ports.numerator ports.stride ports.denominator
  let atDegree (d n : ℕ) : Bool :=
    let A := neffProjectionSplitRun (bitSource sourceWidth) wordExponent family q d n width
      precision ports.numerator ports.stride ports.denominator
    if bit.val < A.resultCount then A.contents input A.depth bit.val else false
  have hGuarded := neffProjectionGuardedArm_read (cap := cap) (degree := raw) (normalized := factor)
    arm ports rfl input degree.val normalized.val hCap (hd.trans_lt hCap) (hn.trans_lt hCap)
    hObserved bit
  refine (dispatchWorker_eq (wordExponent := wordExponent) (family := family) (e := e)
    (width := width) (precision := precision) (workspace := workspace) (clock := clock)
    ports i.val input bit).trans (hGuarded.trans ?_)
  change (decide (raw ≤ cap ∧ factor ≤ cap ∧ degree.val = raw ∧ normalized.val = factor) &&
    atDegree (min raw cap) (min factor cap)) = if i = neffProjectionDispatchIndex degree normalized
      then atDegree degree.val normalized.val else false
  by_cases h : i = neffProjectionDispatchIndex degree normalized
  · have hRaw : raw = degree.val := (congrArg (fun z : Fin (2 ^ (e + e)) =>
      z.val / 2 ^ e) h).trans (block_address_div degree normalized)
    have hNorm : factor = normalized.val := (congrArg (fun z : Fin (2 ^ (e + e)) =>
      z.val % 2 ^ e) h).trans (block_address_mod degree normalized)
    have hMinRaw : min raw cap = degree.val := by rw [hRaw, min_eq_left hd]
    have hMinNorm : min factor cap = normalized.val := by rw [hNorm, min_eq_left hn]
    have good : raw ≤ cap ∧ factor ≤ cap ∧ degree.val = raw ∧ normalized.val = factor := by
      rw [hRaw, hNorm]
      exact ⟨hd, hn, rfl, rfl⟩
    rw [decide_eq_true good, Bool.true_and, ite_eq_left h]
    exact congrArg₂ atDegree hMinRaw hMinNorm
  · have bad : ¬ (raw ≤ cap ∧ factor ≤ cap ∧ degree.val = raw ∧ normalized.val = factor) := by
      rintro ⟨_, _, hRaw, hNorm⟩
      exact h (dispatchIndex_unique degree normalized i hRaw.symm hNorm.symm)
    rw [decide_eq_false bad, Bool.false_and, ite_eq_right h]

/-- Exactly one degree pair can contribute, and it presents its common shortened output prefix. -/
theorem neffProjectionDispatch_select (source : LayerSchedule) (wordExponent : List Bool → ℕ)
    (family : List Bool → LayerSchedule) {e q cap width precision workspace clock : ℕ}
    (ports : NeffProjectionPorts) (input : Fin source.literalCount → Bool)
    {degree normalized : ℕ} (hCodes : cap < 2 ^ e) (hCap : cap < 2 ^ (2 ^ q))
    (hd : degree ≤ cap) (hn : normalized ≤ cap)
    (hObserved : NeffProjectionObservedDegrees q ports (source.contents input source.depth)
      degree normalized)
    (hWorkspace : ∀ i : Fin (2 ^ (e + e)),
      (neffProjectionDispatchArm source.width wordExponent family e q cap width precision
        ports i.val).width ≤ workspace)
    (hClock : ∀ i : Fin (2 ^ (e + e)),
      (neffProjectionDispatchArm source.width wordExponent family e q cap width precision
        ports i.val).depth ≤ clock)
    (bit : Fin (neffProjectionDispatchOutputWidth q cap)) :
    let D := neffProjectionDispatch source wordExponent family e q cap width precision
      workspace clock ports
    let A := neffProjectionSplitRun (bitSource source.width) wordExponent family q degree
      normalized width precision ports.numerator ports.stride ports.denominator
    D.contents input D.depth bit.val =
      if bit.val < A.resultCount then
        A.contents (fun i => source.contents input source.depth i.val) A.depth bit.val else
          false := by
  intro D A
  let W := neffProjectionDispatchWorker source.width wordExponent family e q cap width precision
    workspace clock ports
  let B := sturmSharedInputBank source (2 ^ (e + e)) W
  let args : Fin source.width → Bool := fun i => source.contents input source.depth i.val
  let d : Fin (2 ^ e) := ⟨degree, hd.trans_lt hCodes⟩
  let n : Fin (2 ^ e) := ⟨normalized, hn.trans_lt hCodes⟩
  let matchIndex := neffProjectionDispatchIndex d n
  let value := if bit.val < A.resultCount then A.contents args A.depth bit.val else false
  have hZero : (0 : Fin (2 ^ (e + e))).val = 0 := rfl
  have hWidth (i : Fin (2 ^ (e + e))) : (W i.val).width = workspace := max_eq_right (hWorkspace i)
  have hDepth (i : Fin (2 ^ (e + e))) : (W i.val).depth = clock := Nat.add_sub_of_le (hClock i)
  have hWidth₀ : (W 0).width = workspace := hZero ▸ hWidth 0
  have hDepth₀ : (W 0).depth = clock := hZero ▸ hDepth 0
  have hArgs : NeffProjectionObservedDegrees q ports ((bitSource source.width).contents args 0)
      degree normalized := by rwa [neffProjectionDispatch_sourceContents]
  have hSelected (i : Fin (2 ^ (e + e))) :
      B.contents input B.depth (i.val * (W 0).width + bit.val) =
        if i = matchIndex then value else false := by
    exact (sturmSharedInputBank_read source W (fun _ => rfl) (fun j => (hWidth j).trans
      hWidth₀.symm)
      (fun j => (hDepth j).trans hDepth₀.symm) input i bit).trans
      (dispatchWorker_selected (wordExponent := wordExponent) (family := family) (width := width)
        (precision := precision) (workspace := workspace) (clock := clock) ports args d n hd hn
        hCap hArgs i bit)
  have hD := sturmWordDisjunction_eval B (e + e) (neffProjectionDispatchOutputWidth q cap)
    (fun b i => i * (W 0).width + b) input bit
  change D.circuit.eval input bit = _ at hD
  rw [← D.eval_eq_contents input bit, hD]
  change decide (∃ i : Fin (2 ^ (e + e)), B.contents input B.depth
    (i.val * (W 0).width + bit.val) = true) = value
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i = matchIndex
    · rwa [hSelected, ite_eq_left h] at hi
    · rw [hSelected, ite_eq_right h] at hi
      exact (Bool.false_ne_true hi).elim
  · intro hv
    exact ⟨matchIndex, (hSelected _).trans ((ite_eq_left rfl).trans hv)⟩

end RelativizedClasses
