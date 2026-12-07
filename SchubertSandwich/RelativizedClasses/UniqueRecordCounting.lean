import SchubertSandwich.RelativizedClasses.OneQueryPadding

/-! # Witness counts with a unique accepted record

A counting verifier reads a record before the ordinary witness. The oracle is asked
whether the record has a refutation, and the remaining predicate is polynomial-time.
When exactly one record survives, its contribution is precisely the ordinary count.
-/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- A unique list of the required length gives a unique fixed-length witness prefix. -/
theorem existsUnique_binary_record {n : ℕ} {valid : List Bool → Prop}
    (hunique : ∃! code, valid code) (hlen : ∀ code, valid code → code.length = n) :
    ∃! record : Fin n → Bool, valid (List.ofFn record) := by
  obtain ⟨code, hcode, hu⟩ := hunique
  have hlength := hlen code hcode
  let record : Fin n → Bool := fun i => code.get (i.cast hlength.symm)
  have hrecord : List.ofFn record = code :=
    (List.ofFn_congr hlength code.get).symm.trans (List.ofFn_get code)
  have hvalid : valid (List.ofFn record) := by rwa [hrecord]
  refine ⟨record, hvalid, ?_⟩
  intro other hother
  exact List.ofFn_injective ((hu _ hother).trans hrecord.symm)

/-- One query filters the record prefix before testing the remaining witness. -/
def uniqueRecordVerifier (recordLength : List Bool → ℕ) (oracle : Language)
    (query : List Bool → List Bool) (accept : List Bool → Bool) : Language :=
  {code | let x := pairFst code
    let record := (pairSnd code).take (recordLength x)
    let witness := (pairSnd code).drop (recordLength x)
    query (pair x record) ∉ oracle ∧ accept (pair x (pair record witness)) = true}

/-- Record filtering and the final Boolean computation use a single query. -/
theorem uniqueRecordVerifier_oneQuery {recordLength : List Bool → ℕ} (hlen : UnaryFn recordLength)
    (oracle : Language) {query : List Bool → List Bool} (hq : query ∈ FP)
    {accept : List Bool → Bool} (ha : (fun z => [accept z]) ∈ FP) :
    uniqueRecordVerifier recordLength oracle query accept ∈ PRelOneQuery oracle := by
  have hwidth := hlen.comp pairFst_mem_FP
  have hrecord := take_mem_FP pairSnd_mem_FP hwidth
  have hwitness := drop_mem_FP pairSnd_mem_FP hwidth
  have hquery := mem_FP_comp (mem_FP_pair pairFst_mem_FP hrecord) hq
  have htest := mem_FP_pair pairFst_mem_FP (mem_FP_pair hrecord hwitness)
  have haccept := (FPPred.of_flag ha).comp (mem_FP_comp pairFst_mem_FP htest)
  have hanswer := FPPred.of_flag (getBit_mem_FP pairSnd_mem_FP (UnaryFn.const 0))
  obtain ⟨verdict, hverdict, hverdict_iff⟩ := hanswer.not.and haccept
  refine ⟨_, hquery, verdict, hverdict, fun z => ?_⟩
  rw [← hverdict_iff]
  simp only [uniqueRecordVerifier, Set.mem_ofPred_eq, Function.comp_apply,
    pairFst_pair, pairSnd_pair, List.getElem?_cons_zero, Option.getD_some, decide_eq_true_eq]

/-- A unique accepted prefix contributes one extension for each accepted remaining witness. -/
theorem witnessCount_uniqueRecord (recordLength : List Bool → ℕ) (oracle : Language)
    (query : List Bool → List Bool) (accept : List Bool → Bool) (x : List Bool) (m : ℕ)
    {record : Fin (recordLength x) → Bool}
    (hrecord : query (pair x (List.ofFn record)) ∉ oracle)
    (hunique : ∀ a : Fin (recordLength x) → Bool,
      query (pair x (List.ofFn a)) ∉ oracle → a = record) :
    (((Finset.univ : Finset (Fin m → Bool)).filter fun witness =>
      accept (pair x (pair (List.ofFn record) (List.ofFn witness))) = true).card) =
      witnessCount (uniqueRecordVerifier recordLength oracle query accept)
        (recordLength x + m) x := by
  unfold witnessCount
  refine Finset.card_bij (fun witness _ => Fin.append record witness) ?_ ?_ ?_
  · intro witness hw
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [uniqueRecordVerifier, List.ofFn_fin_append, hrecord] using (Finset.mem_filter.mp hw).2
  · intro left _ right _ heq
    funext i
    have h := congrFun heq (i.natAdd (recordLength x))
    simpa only [Fin.append_right] using h
  · intro combined hcombined
    let a : Fin (recordLength x) → Bool := fun i => combined (i.castAdd m)
    let b : Fin m → Bool := fun i => combined (i.natAdd (recordLength x))
    have happend : Fin.append a b = combined := Fin.append_castAdd_natAdd
    have hsplit : List.ofFn combined = List.ofFn a ++ List.ofFn b := by
      rw [← happend, List.ofFn_fin_append]
    have hpair : query (pair x (List.ofFn a)) ∉ oracle ∧
        accept (pair x (pair (List.ofFn a) (List.ofFn b))) = true := by
      simpa [uniqueRecordVerifier, hsplit] using (Finset.mem_filter.mp hcombined).2
    have ha : a = record := hunique a hpair.1
    refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [← ha]
      exact hpair.2
    · rw [← ha]
      exact happend

/-- One refutation query realizes a count given a unique fixed-length accepted record. -/
theorem mem_SharpPRelOneQuery_of_record {oracle : Language}
    {recordLength witnessLength : List Bool → ℕ} (hr : UnaryFn recordLength)
    (hw : UnaryFn witnessLength) {query : List Bool → List Bool} (hq : query ∈ FP)
    {accept : List Bool → Bool} (ha : (fun z => [accept z]) ∈ FP)
    {f : List Bool → ℕ}
    (hunique : ∀ x, ∃! a : Fin (recordLength x) → Bool,
      query (pair x (List.ofFn a)) ∉ oracle)
    (hcount : ∀ x (a : Fin (recordLength x) → Bool),
      query (pair x (List.ofFn a)) ∉ oracle →
      f x = ((Finset.univ : Finset (Fin (witnessLength x) → Bool)).filter fun witness =>
        accept (pair x (pair (List.ofFn a) (List.ofFn witness))) = true).card) :
    f ∈ SharpPRelOneQuery oracle := by
  apply mem_SharpPRelOneQuery_of_unary_length (hr.add hw)
    (uniqueRecordVerifier_oneQuery hr oracle hq ha)
  intro x
  obtain ⟨a, ha, hu⟩ := hunique x
  exact (hcount x a ha).trans (witnessCount_uniqueRecord recordLength oracle query accept x
    (witnessLength x) ha hu)

end RelativizedClasses
