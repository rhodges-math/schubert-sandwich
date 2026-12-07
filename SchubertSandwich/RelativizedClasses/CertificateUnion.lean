import SchubertSandwich.RelativizedClasses.CertificatesNP

/-!
# Tagged polynomial certificates and total oracle queries

A tag selects one of two ordinary polynomial certificate verifiers. Polynomial-time guards and
preprocessing preserve this certificate class; a false input tag consequently gives a fixed negative
answer while true tags retain the original NP language.
-/

namespace RelativizedClasses

open Complexity

/-- A tagged certificate chooses a verifier and retains its own original length bound. -/
def unionCertificateVerifier (p q : Polynomial ℕ) (left right : Language) : Language :=
  {z | let input := pairFst z
       let certificate := pairSnd z
       let bits := certificate.drop 1
       ((certificate[0]?).getD false = false ∧ bits.length ≤ p.eval input.length ∧
         pair input bits ∈ left) ∨
       ((certificate[0]?).getD false = true ∧ bits.length ≤ q.eval input.length ∧
         pair input bits ∈ right)}

/-- The tagged union verifier is polynomial-time when its two component verifiers are. -/
theorem unionCertificateVerifier_mem_P (p q : Polynomial ℕ) {left right : Language}
    (hleft : left ∈ P) (hright : right ∈ P) :
    unionCertificateVerifier p q left right ∈ P := by
  have hpayload := drop_mem_FP pairSnd_mem_FP (UnaryFn.const 1)
  have hinputLength := UnaryFn.length pairFst_mem_FP
  have htag := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)
  have hquery := mem_FP_pair pairFst_mem_FP hpayload
  have hfirst := (FPPred.le (UnaryFn.length hpayload) (polynomial_eval_unary p hinputLength)).and
    ((fpPred_of_mem_P hleft).comp hquery)
  have hsecond := (FPPred.le (UnaryFn.length hpayload) (polynomial_eval_unary q hinputLength)).and
    ((fpPred_of_mem_P hright).comp hquery)
  apply mem_P_of_fpPred (((htag.not.and hfirst).or (htag.and hsecond)).of_iff ?_)
  intro z
  dsimp only [unionCertificateVerifier, Set.ofPred]
  cases ((pairSnd z)[0]?).getD false <;> simp
  all_goals
    intro _
    rfl

/-- Bounded existential polynomial-time languages are closed under union by one certificate tag. -/
theorem polyExistsClass_P_union {left right : Language}
    (hleft : left ∈ polyExistsClass P) (hright : right ∈ polyExistsClass P) :
    left ∪ right ∈ polyExistsClass P := by
  obtain ⟨p, first, hfirst, rfl⟩ := hleft
  obtain ⟨q, second, hsecond, rfl⟩ := hright
  refine ⟨p + q + 1, unionCertificateVerifier p q first second,
    unionCertificateVerifier_mem_P p q hfirst hsecond, ?_⟩
  ext x
  change ((∃ bits, bits.length ≤ p.eval x.length ∧ pair x bits ∈ first) ∨
    (∃ bits, bits.length ≤ q.eval x.length ∧ pair x bits ∈ second)) ↔ _
  constructor
  · intro h
    rcases h with ⟨bits, hlen, hmem⟩ | ⟨bits, hlen, hmem⟩
    · refine ⟨false :: bits, ?_, ?_⟩
      · simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_one]
        omega
      · simpa only [unionCertificateVerifier, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair,
          List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons, List.drop_zero,
          Bool.false_eq_true, false_and, or_false, true_and] using And.intro hlen hmem
    · refine ⟨true :: bits, ?_, ?_⟩
      · simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_one]
        omega
      · simpa only [unionCertificateVerifier, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair,
          List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons, List.drop_zero,
          Bool.true_eq_false, false_and, false_or, true_and] using And.intro hlen hmem
  · rintro ⟨bits, _, hmem⟩
    change unionCertificateVerifier p q first second (pair x bits) at hmem
    dsimp only [unionCertificateVerifier, Set.ofPred] at hmem
    rw [pairFst_pair, pairSnd_pair] at hmem
    rcases hmem with ⟨_, hlen, hmem⟩ | ⟨_, hlen, hmem⟩
    · exact Or.inl ⟨bits.drop 1, hlen, hmem⟩
    · exact Or.inr ⟨bits.drop 1, hlen, hmem⟩

/-- The tagged certificate union belongs to the machine-defined NP class. -/
theorem union_mem_NP_of_polyExistsClass_P {left right : Language}
    (hleft : left ∈ polyExistsClass P) (hright : right ∈ polyExistsClass P) :
    left ∪ right ∈ NP :=
  polyExistsClass_P_subset_NP (polyExistsClass_P_union hleft hright)

/-- Guarded polynomial-time preprocessing preserves bounded polynomial certificates. -/
theorem polyExistsClass_P_guard_preimage {language : Language} {preprocess : List Bool → List Bool}
    {guard : List Bool → Prop} (hlanguage : language ∈ polyExistsClass P)
    (hpreprocess : preprocess ∈ FP) (hguard : FPPred guard) :
    {x | guard x ∧ preprocess x ∈ language} ∈ polyExistsClass P := by
  obtain ⟨p, verifier, hverify, rfl⟩ := hlanguage
  obtain ⟨bound, hbound⟩ := unaryFn_polynomial_bound
    (polynomial_eval_unary p (UnaryFn.length hpreprocess))
  let checker : Language := {z | guard (pairFst z) ∧
    (pairSnd z).length ≤ p.eval (preprocess (pairFst z)).length ∧
    pair (preprocess (pairFst z)) (pairSnd z) ∈ verifier}
  have hchecker : checker ∈ P := by
    have hsource := mem_FP_comp pairFst_mem_FP hpreprocess
    exact mem_P_of_fpPred ((hguard.comp pairFst_mem_FP).and
      ((FPPred.le (UnaryFn.length pairSnd_mem_FP)
        (polynomial_eval_unary p (UnaryFn.length hsource))).and
          ((fpPred_of_mem_P hverify).comp (mem_FP_pair hsource pairSnd_mem_FP))))
  refine ⟨bound, checker, hchecker, ?_⟩
  ext x
  constructor
  · rintro ⟨hguarded, bits, hlen, hmem⟩
    refine ⟨bits, hlen.trans (hbound x), ?_⟩
    simpa only [checker, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair] using
      And.intro hguarded (And.intro hlen hmem)
  · rintro ⟨bits, _, hmem⟩
    change checker (pair x bits) at hmem
    dsimp only [checker, Set.ofPred] at hmem
    rw [pairFst_pair, pairSnd_pair] at hmem
    exact ⟨hmem.1, bits, hmem.2.1, hmem.2.2⟩

/-- True input tags request membership; false tags are a fixed negative dummy query. -/
def guardedQuery (language : Language) : Language :=
  {query | (query[0]?).getD false = true ∧ query.drop 1 ∈ language}

/-- Prefixing a true tag preserves the exact original membership question. -/
theorem guardedQuery_true (language : Language) (query : List Bool) :
    true :: query ∈ guardedQuery language ↔ query ∈ language := by
  simp [guardedQuery]

/-- Every false-tagged query has the fixed negative answer, regardless of its payload. -/
theorem guardedQuery_false (language : Language) (payload : List Bool) :
    false :: payload ∉ guardedQuery language := by
  simp [guardedQuery]

/-- The guarded total query language has genuine NP certificates. -/
theorem guardedQuery_mem_NP {language : Language} (hlanguage : language ∈ polyExistsClass P) :
    guardedQuery language ∈ NP := by
  exact polyExistsClass_P_subset_NP (polyExistsClass_P_guard_preimage hlanguage
    (drop_mem_FP id_mem_FP (UnaryFn.const 1)) (FPPred.getBit id_mem_FP (UnaryFn.const 0)))

end RelativizedClasses
