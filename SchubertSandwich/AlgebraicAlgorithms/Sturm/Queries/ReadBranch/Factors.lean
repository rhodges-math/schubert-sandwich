import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Metadata

/-! # Each local multiplier reads the triple of consecutive active degrees -/

namespace RelativizedClasses

open PolynomialSystems

/-- If the right rank at the two-position offset is missing, both gathered sign bits are false. -/
theorem sturmLocalGather_right_padding {S : LayerSchedule} {q rankBase valueBase : ℕ}
    (input : Fin S.literalCount → Bool) (rank : Fin (2 ^ q)) (bit : Fin 2)
    (h : ∀ j : Fin (2 ^ q), S.contents input S.depth (rankBase + ((rank.val + 2) * 2 ^ q +
      j.val)) = false) :
    (sturmLocalGather S q rankBase valueBase).circuit.eval input
      ⟨rank.val * 2 + bit.val, block_address_lt rank bit⟩ = false := by
  let out : Fin (2 ^ q * 2) := ⟨rank.val * 2 + bit.val, block_address_lt rank bit⟩
  unfold sturmLocalGather
  refine (sturmSelectionSchedule_eval (sturmLocalRankAddress q rankBase 0)
    (sturmLocalRankAddress q rankBase 1) (sturmLocalRankAddress q rankBase 2)
    (sturmLocalValueAddress q valueBase) input out).trans ?_
  apply decide_eq_false
  rintro ⟨term, _, _, ht, _⟩
  unfold sturmLocalRankAddress at ht
  dsimp only at ht
  rw [block_address_mod out term, block_address_div out term,
    show out.val / 2 = rank.val from block_address_div rank bit] at ht
  let j : Fin (2 ^ q) := ⟨term.val % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  change S.contents input S.depth (rankBase + ((rank.val + 2) * 2 ^ q + j.val)) = true at ht
  rw [h j] at ht
  exact Bool.false_ne_true ht

namespace SturmProjectionBranch

private theorem pivotFrame_factor (B : SturmProjectionBranch) (S : LayerSchedule)
    (input : Fin S.literalCount → Bool)
    {R : Type*} [CommRing R] (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (h : SturmEndpointSignReads f a b B.leftDegree B.rightDegree B.capacity B.columns
      (S.contents input S.depth) B.base)
    (u v w : Fin B.capacity) (bit : Fin 2) :
    let P := B.pivotFrame S
    let k := sturmLocalTableIndex u v w
    P.contents input P.depth ((B.pivotWorker S).width + (k.val * 2 + bit.val)) =
      sturmSignBit (SignType.sign (f (sturmLocalDegreeTest a b B.leftDegree B.rightDegree
        u.rev.val v.rev.val w.rev.val))) bit := by
  intro P k
  let D := B.degreeFrame S
  let t : Fin B.localWidth := ⟨k.val * 2 + bit.val, block_address_lt k bit⟩
  let i := t.castLE (Nat.le_add_right _ 6)
  have ht := sturmCarryFrame_retained D (B.pivotWorker S) (B.localWidth + 6) (B.pivotRetained
    S) input i
  rw [pivotRetained, ite_eq_left (show i.val < B.localWidth from t.isLt)] at ht
  refine ht.trans ?_
  have he := sturmProjectionLocalTable_read f a b (S := D) (q := B.q) (base := (B.degreeWorker
    S).width + B.base)
    B.columns input
    (B.degreeFrame_signs f a b S input h) u v w bit
  let route := sturmProjectionLocalRoute B.q ((B.degreeWorker S).width + B.base) B.columns
  let L := sturmProjectionLocalTable D B.q ((B.degreeWorker S).width + B.base) B.columns
  let args := fun j : Fin B.localWidth => (route j.val).eval (D.contents input D.depth)
  have hEval : L.circuit.eval input t = (route t.val).eval (D.contents input D.depth) := by
    refine (L.eval_eq_contents input t).trans ?_
    have hRoute := LayerSchedule.routeInto_contents D (bitSource B.localWidth) route input
    exact (congrFun hRoute t.val).trans (bitSource_contents args t)
  exact hEval.symm.trans he

/-- Inactive triples have zero signs in the padded factor array. -/
noncomputable def localFactorValue {R : Type*} [CommRing R] (B : SturmProjectionBranch)
    (f : R →+* ℝ)
    (a b : SymbolicSturmRow R) (degrees : List ℕ) (j : ℕ) : SignType :=
  if j + 2 < degrees.length then SignType.sign (f (a.localLeadingTest b B.leftDegree B.rightDegree
    degrees j))
  else .zero

/-- The endpoint frame stores the sign of each local factor determined from the ranked pivot
degrees. -/
theorem endpointFactor_read {R : Type*} [CommRing R] (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (B : SturmProjectionBranch) (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (h : SturmEndpointSignReads f a b B.leftDegree B.rightDegree B.capacity B.columns
      (S.contents input S.depth) B.base) (i : Fin B.capacity) (bit : Fin 2) :
    let E := B.endpointFrame S
    let degrees := sturmRankDegrees (B.pivotFlags S input)
    E.contents input E.depth ((B.endpointRegisters S).factors (2 * i.val + bit.val)) =
      sturmSignBit (B.localFactorValue f a b degrees i.val) bit := by
  intro E degrees
  let P := B.pivotFrame S
  let F := B.factorFrame S
  let W := B.factorWorker S
  let seed := fun k : Fin P.width => P.contents input P.depth k.val
  let raw : Fin (B.capacity * 2) := ⟨i.val * 2 + bit.val, block_address_lt i bit⟩
  let addr : Fin (2 * B.capacity + 6) :=
    ⟨raw.val, raw.isLt.trans_le (by rw [Nat.mul_comm]; exact Nat.le_add_right _ _)⟩
  have hRead := sturmCarryFrame_retained F (B.metadataWorker S) (2 * B.capacity + 6)
    (B.metadataRetained S) input addr
  change E.contents input E.depth ((B.metadataWorker S).width + addr.val) = _ at hRead
  have hBound : addr.val < 2 * B.capacity := by
    change raw.val < 2 * B.capacity
    rw [Nat.mul_comm 2 B.capacity]
    exact raw.isLt
  have hDiv : addr.val / 2 = i.val := block_address_div i bit
  rw [metadataRetained, ite_eq_left hBound, hDiv] at hRead
  rw [show 2 * i.val + bit.val = addr.val by rw [Nat.mul_comm 2 i.val]]
  refine hRead.trans ?_
  let flags := B.pivotFlags S input
  have hd : degrees.length = (stableIndices flags).length := List.length_map _
  have hdN : degrees.length ≤ B.capacity := by
    change (sturmRankDegrees flags).length ≤ B.capacity
    unfold sturmRankDegrees stableIndices
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans_eq List.length_ofFn
  unfold localFactorValue
  by_cases hCap : i.val + 2 < B.capacity
  · rw [ite_eq_left hCap, AddressedGate.eval]
    refine (sturmCarryFrame_read P W (B.capacity * B.capacity + 6) (B.factorRetained S) input
      raw).trans ?_
    let spec := bitSource P.width
    let j : Fin B.capacity := ⟨i.val + 1, by omega⟩
    let k : Fin B.capacity := ⟨i.val + 2, hCap⟩
    have hRank (r p : Fin B.capacity) :
        spec.contents seed spec.depth (0 + (r.val * B.capacity + p.val)) =
        (rankMatchingSchedule B.q).circuit.eval flags ⟨r.val * B.capacity + p.val,
          block_address_lt r p⟩ := by
      change spec.contents seed 0 (0 + _) = _
      rw [sturmCopySource_contents P input, Nat.zero_add]
      exact B.pivotFrame_rank S input r p
    by_cases active : i.val + 2 < degrees.length
    · let h0 : i.val < (stableIndices flags).length := by omega
      let h1 : j.val < (stableIndices flags).length := by dsimp only [j]; omega
      let h2 : k.val < (stableIndices flags).length := by dsimp only [k]; omega
      let u := (stableIndices flags)[i.val]'h0
      let v := (stableIndices flags)[j.val]'h1
      let w := (stableIndices flags)[k.val]'h2
      have hh (r : Fin B.capacity) (hr : r.val < (stableIndices flags).length) (p : Fin
        B.capacity) :=
        (hRank r p).trans (sturmRankMask_active flags r hr p)
      refine (sturmLocalGather_read (S := spec) (rankBase := 0) (valueBase :=
        (B.pivotWorker S).width)
        seed i u v w bit (hh i h0) (hh j h1) (hh k h2)).trans ?_
      change spec.contents seed 0 _ = _
      rw [sturmCopySource_contents P input, ite_eq_left active]
      have hf := pivotFrame_factor B S input f a b h u v w bit
      rw [← sturmRankDegrees_read flags i.val h0, ← sturmRankDegrees_read flags j.val h1,
        ← sturmRankDegrees_read flags k.val h2] at hf
      exact hf
    · rw [ite_eq_right active]
      have padded : (stableIndices flags).length ≤ k.val := by dsimp only [k]; omega
      refine (sturmLocalGather_right_padding (S := spec) (rankBase := 0) (valueBase :=
        (B.pivotWorker S).width) seed i bit
        (fun p => (hRank k p).trans (sturmRankMask_padding flags k p padded))).trans ?_
      fin_cases bit <;> rfl
  · have active : ¬ i.val + 2 < degrees.length := by omega
    rw [ite_eq_right hCap, AddressedGate.eval, ite_eq_right active]
    fin_cases bit <;> rfl

end SturmProjectionBranch

end RelativizedClasses
