import SchubertSandwich.Permanents.ClauseBatches

/-! # Canonical decoding of a bounded CNF wire -/

namespace Permanents

open Complexity Complexity.SAT LinearProgramming
open scoped Classical

/-- Read the literal list using the clause's encoded start and length. -/
def recordedClause (code : List Bool) (i : ℕ) : Clause :=
  (List.range (cnfClauseLength code i)).map (cnfReadLit code i)

/-- Read all clauses in their encoded order. -/
def recordedFormula (code : List Bool) : CNF :=
  (List.range (cnfClauseCount code)).map (recordedClause code)

/-- Each clause is recovered exactly from a canonical formula. -/
theorem recordedClause_encode (f : CNF) (i : ℕ) (hi : i < f.length) :
    recordedClause f.encode i = f[i] := by
  unfold recordedClause
  rw [cnfClauseLength_encode f i hi]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
  · intro j _ hj
    rw [List.getElem_map, List.getElem_range, cnfReadLit_encode f i hi j hj]

/-- Reading the canonical formula code recovers its entire clause list. -/
theorem recordedFormula_encode (f : CNF) : recordedFormula f.encode = f := by
  unfold recordedFormula
  rw [cnfClauseCount_encode]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
  · intro i _ hi
    rw [List.getElem_map, List.getElem_range, recordedClause_encode f i hi]

private theorem recordedClause_fp {F : List Bool → List Bool} {I : List Bool → ℕ}
    (hF : F ∈ FP) (hI : UnaryFn I) :
    (fun z => CNF.encode [recordedClause (F z) (I z)]) ∈ FP := by
  have hf := flatMap_range_mem_FP'
    (e := fun z j => Clause.encode [cnfReadLit (F z) (I z) j])
    (cnfClauseLength_unary hF hI)
    (cnfReadLit_FP (mem_FP_comp pairFst_mem_FP hF) (hI.comp pairFst_mem_FP) UnaryFn.index).encode
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP hf (constFn_mem_FP [true, false])) fun z => ?_
  simp only [recordedClause, CNF.encode_cons, CNF.encode_nil, List.append_nil, clauseEncode_map]

/-- The canonical code with the declared width and recorded clause list. -/
def boundedCNFReplay (wire : List Bool) : List Bool :=
  boundedCNFCode (pairFst wire).length (recordedFormula (pairSnd wire))

/-- The canonical re-encoding of the record is polynomial-time computable. -/
theorem boundedCNFReplay_mem_FP : boundedCNFReplay ∈ FP := by
  let writer (code : List Bool) (i _ : ℕ) := [recordedClause code i]
  have hw : clauseBatchCode (fun _ => 0) writer ∈ FP :=
    clauseBatchCode_mem_FP (fun _ => UnaryFn.const 0) (fun hf hi _ => recordedClause_fp hf hi)
  refine mem_FP_of_eq hw fun z => ?_
  simp only [clauseBatchCode, clauseBatchScanWidth, Finset.sum_const_zero,
    Nat.add_zero, boundedCNFReplay, recordedFormula, writer, ← List.map_eq_flatMap]

/-- A raw bounded 3-CNF wire is the canonical code of a formula with the declared domain. -/
def ValidThreeCNFCode (wire : List Bool) : Prop :=
  ∃ (width : ℕ) (f : CNF), wire = boundedCNFCode width f ∧ CNFInWidth width f ∧ CNFThree f

/-- The satisfying assignment count of bounded 3-CNF wires, extended by zero. -/
noncomputable def threeCNFCount (wire : List Bool) : ℕ :=
  if ValidThreeCNFCode wire then boundedCNFCount wire else 0

/-- A canonical, well-formed 3-CNF wire counts exactly its declared assignments. -/
theorem threeCNFCount_code (width : ℕ) (f : CNF) (hv : CNFInWidth width f) (hs : CNFThree f) :
    threeCNFCount (boundedCNFCode width f) = countCNF width f := by
  rw [threeCNFCount, ite_eq_left ⟨width, f, rfl, hv, hs⟩, boundedCNFCount_code]

/-- A string outside the 3-CNF input domain has count zero. -/
theorem threeCNFCount_of_invalid {wire : List Bool} (h : ¬ValidThreeCNFCode wire) :
    threeCNFCount wire = 0 := ite_eq_right h

/-- Canonical bounded formula codes uniquely determine their width and formula. -/
theorem boundedCNFCode_inj {n m : ℕ} {f g : CNF}
    (h : boundedCNFCode n f = boundedCNFCode m g) : n = m ∧ f = g := by
  have h₁ := congrArg (fun code => (pairFst code).length) h
  have h₂ := congrArg (fun code => recordedFormula (pairSnd code)) h
  simp only [boundedCNFCode, pairFst_pair, List.length_replicate] at h₁
  simp only [boundedCNFCode, pairSnd_pair, recordedFormula_encode] at h₂
  exact ⟨h₁, h₂⟩

private def ThreeCNFRecordChecks (width : ℕ) (code : List Bool) : Prop :=
  ∀ i < cnfClauseCount code, cnfClauseLength code i ≤ 3 ∧
    ∀ j < cnfClauseLength code i, (cnfReadLit code i j).var < width

private theorem validThreeCNFCode_iff (wire : List Bool) :
    ValidThreeCNFCode wire ↔ boundedCNFReplay wire = wire ∧
      ThreeCNFRecordChecks (pairFst wire).length (pairSnd wire) := by
  constructor
  · rintro ⟨n, f, rfl, hv, ht⟩
    refine ⟨?_, ?_⟩
    · simp only [boundedCNFReplay, boundedCNFCode, pairFst_pair, pairSnd_pair,
        List.length_replicate, recordedFormula_encode]
    · simp only [boundedCNFCode, pairFst_pair, pairSnd_pair, List.length_replicate,
        ThreeCNFRecordChecks, cnfClauseCount_encode]
      intro i hi
      rw [cnfClauseLength_encode f i hi]
      refine ⟨ht f[i] (List.getElem_mem hi), fun j hj => ?_⟩
      rw [cnfReadLit_encode f i hi j hj]
      exact hv f[i] (List.getElem_mem hi) f[i][j] (List.getElem_mem hj)
  · rintro ⟨hreplay, hc⟩
    refine ⟨(pairFst wire).length, recordedFormula (pairSnd wire), hreplay.symm, ?_, ?_⟩
    · intro clause hm l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
      exact (hc i (List.mem_range.mp hi)).2 j (List.mem_range.mp hj)
    · intro clause hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      simpa only [recordedClause, List.length_map, List.length_range] using
        (hc i (List.mem_range.mp hi)).1

private theorem threeCNFClauseCheck_fp {W I : List Bool → ℕ} {F : List Bool → List Bool}
    (hw : UnaryFn W) (hF : F ∈ FP) (hI : UnaryFn I) :
    FPPred (fun z => cnfClauseLength (F z) (I z) ≤ 3 ∧
      ∀ j < cnfClauseLength (F z) (I z), (cnfReadLit (F z) (I z) j).var < W z) := by
  have hlen := cnfClauseLength_unary hF hI
  have hread := cnfReadLit_FP (mem_FP_comp pairFst_mem_FP hF)
    (hI.comp pairFst_mem_FP) UnaryFn.index
  refine ((FPPred.le hlen (UnaryFn.const 3)).and
    (FPPred.forall_lt hlen (FPPred.lt hread.index (hw.comp pairFst_mem_FP)))).of_iff ?_
  intro z
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- Validity of the bounded width-three wire is decidable in deterministic polynomial time. -/
theorem validThreeCNFCode_fpPred : FPPred ValidThreeCNFCode := by
  have hsize := cnfClauseCount_unary pairSnd_mem_FP
  have hw := UnaryFn.length (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
  have hread := threeCNFClauseCheck_fp hw (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) UnaryFn.index
  have htest := (FPPred.eqString boundedCNFReplay_mem_FP id_mem_FP).and
    (FPPred.forall_lt hsize hread)
  apply htest.of_iff
  intro z
  rw [validThreeCNFCode_iff, ThreeCNFRecordChecks]
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate, id_eq]

end Permanents
