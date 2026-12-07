import SchubertSandwich.Permanents.ExactlyOneOrientations

/-! # Pair labels in the exactly-one variable gadgets

The padded cyclic pairs correspond to occurrences together with the unused variables. This
bijection makes each pair incident to exactly one clause port or one unused-variable port.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- The pair index of an occurrence is its increasing rank within the variable fibre. -/
theorem occurrencePair_rank (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (occurrence : Fin occurrenceCount) :
    (system.occurrencePair occurrence).2.val = fibreRank system.var occurrence :=
  fibreRankEquiv_apply system.var (system.var occurrence) ⟨occurrence, rfl⟩

private def occurrenceOrUnused (system : ClauseSystem variableCount clauseCount occurrenceCount) :
    Fin occurrenceCount ⊕ system.UnusedVariable → system.VariablePair :=
  Sum.elim system.occurrencePair system.unusedPair

private theorem occurrenceOrUnused_injective
    (system : ClauseSystem variableCount clauseCount occurrenceCount) :
    Function.Injective (occurrenceOrUnused system) := by
  intro left right h
  have hlabel := congrArg Sigma.fst h
  have hrank := congrArg (fun pair : system.VariablePair => pair.2.val) h
  cases left with
  | inl i =>
      cases right with
      | inl j =>
          have hij : i = j := fibreRank_injective_of_label system.var hlabel (by
            simpa only [occurrenceOrUnused, Sum.elim_inl, occurrencePair_rank] using hrank)
          exact congrArg Sum.inl hij
      | inr j =>
          have hbound := (fibreRankEquiv system.var (system.var i) ⟨i, rfl⟩).isLt
          have hpositive : 0 < fibreCount system.var (system.var i) :=
            lt_of_le_of_lt (Nat.zero_le _) hbound
          change system.var i = j.val at hlabel
          rw [hlabel, j.property] at hpositive
          omega
  | inr i =>
      cases right with
      | inl j =>
          have hbound := (fibreRankEquiv system.var (system.var j) ⟨j, rfl⟩).isLt
          have hpositive : 0 < fibreCount system.var (system.var j) :=
            lt_of_le_of_lt (Nat.zero_le _) hbound
          change i.val = system.var j at hlabel
          rw [← hlabel, i.property] at hpositive
          omega
      | inr j => exact congrArg Sum.inr (Subtype.ext hlabel)

private theorem occurrenceOrUnused_surjective
    (system : ClauseSystem variableCount clauseCount occurrenceCount) :
    Function.Surjective (occurrenceOrUnused system) := by
  rintro ⟨var, rank⟩
  by_cases hzero : fibreCount system.var var = 0
  · refine ⟨.inr ⟨var, hzero⟩, ?_⟩
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Fin.ext
      have h := rank.isLt
      simp only [hzero, Nat.zero_max] at h
      change 0 = rank.val
      omega
  · have hpositive : 0 < fibreCount system.var var := Nat.pos_of_ne_zero hzero
    let r : Fin (fibreCount system.var var) := ⟨rank.val, by
      simpa only [Nat.max_eq_left hpositive] using rank.isLt⟩
    let occurrence := (fibreRankEquiv system.var var).symm r
    refine ⟨.inl occurrence.val, ?_⟩
    have hlabel := occurrence.property
    apply Sigma.ext hlabel
    apply (Fin.heq_ext_iff (congrArg (fun var => max (fibreCount system.var var) 1) hlabel)).mpr
    change (system.occurrencePair occurrence.val).2.val = rank.val
    rw [occurrencePair_rank]
    have h := congrArg Fin.val ((fibreRankEquiv system.var var).apply_symm_apply r)
    simpa only [fibreRankEquiv_apply] using h

/-- Every variable pair carries exactly one occurrence incidence or one unused incidence. -/
def variablePairIncidenceEquiv (system : ClauseSystem variableCount clauseCount occurrenceCount) :
    Fin occurrenceCount ⊕ system.UnusedVariable ≃ system.VariablePair :=
  Equiv.ofBijective (occurrenceOrUnused system)
    ⟨occurrenceOrUnused_injective system, occurrenceOrUnused_surjective system⟩

end Permanents.ClauseSystem
