import SchubertSandwich.RangeAvoidance.ReverseWalk

/-!
# Local validity of padded reverse traces

The initial state, least-predecessor equations, first failure, and prescribed padding determine
the entire reverse record uniquely. These local equations are suitable for finite refutations.
-/

namespace RangeAvoidance

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Local equations specifying the unique least-predecessor reverse trace. -/
structure ReverseWalkSpec (c : α → α × Bool) (padding state : α) (bits : List Bool)
    (record : ReverseWalkRecord α) : Prop where
  /-- The state trace has one entry per stage, including the initial state. -/
  length : record.states.length = bits.length + 1
  /-- The stopping stage is in the prescribed range. -/
  stop_le : record.stop ≤ bits.length
  /-- The trace begins at the given final state. -/
  initial : record.states.getD 0 padding = state
  /-- Every successful stage uses the least compatible predecessor. -/
  edge : ∀ i, i < record.stop →
    leastPreimage c (record.states.getD i padding, bits.getD i false) =
      some (record.states.getD (i + 1) padding)
  /-- A stop before the last stage certifies absence of a predecessor. -/
  failed : record.stop < bits.length →
    leastPreimage c (record.states.getD record.stop padding, bits.getD record.stop false) = none
  /-- Every state after stopping is the one prescribed padding label. -/
  padded : ∀ i, record.stop < i → record.states.getD i padding = padding

/-- The recursively computed reverse record satisfies every local trace equation. -/
theorem reverseRecord_spec (c : α → α × Bool) (padding state : α) (bits : List Bool) :
    ReverseWalkSpec c padding state bits (reverseRecord c padding state bits) := by
  induction bits generalizing state with
  | nil =>
      refine ⟨rfl, le_rfl, rfl, ?_, ?_, ?_⟩
      · intro i hi
        change i < 0 at hi
        omega
      · intro h
        change 0 < 0 at h
        omega
      · intro i hi
        change 0 < i at hi
        exact List.getD_eq_default [state] padding (by simp only [List.length_singleton]; omega)
  | cons bit bits ih =>
      cases h : leastPreimage c (state, bit) with
      | none =>
          simp only [reverseRecord, h]
          refine ⟨by simp, Nat.zero_le _, rfl, ?_, ?_, ?_⟩
          · intro i hi
            dsimp only at hi
            omega
          · intro _
            exact h
          · intro i hi
            dsimp only at hi
            cases i with
            | zero => omega
            | succ i => exact List.getElem?_getD_replicate_default_eq padding (bits.length + 1) i
      | some previous =>
          have ht := ih previous
          simp only [reverseRecord, h]
          refine ⟨?_, Nat.succ_le_succ ht.stop_le, rfl, ?_, ?_, ?_⟩
          · simpa only [List.length_cons] using congrArg Nat.succ ht.length
          · intro i hi
            dsimp only at hi
            cases i with
            | zero =>
                simpa only [List.getD_cons_zero, List.getD_cons_succ, ht.initial] using h
            | succ i =>
                simpa only [List.getD_cons_succ] using ht.edge i (by omega)
          · intro hstop
            dsimp only at hstop
            simpa only [List.getD_cons_succ] using ht.failed (by simpa using hstop)
          · intro i hi
            dsimp only at hi
            cases i with
            | zero => omega
            | succ i =>
                simpa only [List.getD_cons_succ] using ht.padded i (by omega)

/-- Two valid traces have equal states through the shorter successful prefix. -/
theorem ReverseWalkSpec.prefix_eq {c : α → α × Bool} {padding state : α} {bits : List Bool}
    {first second : ReverseWalkRecord α}
    (hfirst : ReverseWalkSpec c padding state bits first)
    (hsecond : ReverseWalkSpec c padding state bits second)
    (i : ℕ) (hif : i ≤ first.stop) (his : i ≤ second.stop) :
    first.states.getD i padding = second.states.getD i padding := by
  induction i with
  | zero => exact hfirst.initial.trans hsecond.initial.symm
  | succ i ih =>
      have hstate := ih (by omega) (by omega)
      have hleft := hfirst.edge i (by omega)
      have hright := hsecond.edge i (by omega)
      rw [hstate] at hleft
      exact Option.some.inj (hleft.symm.trans hright)

/-- The first failed predecessor search determines a unique stopping stage. -/
theorem ReverseWalkSpec.stop_eq {c : α → α × Bool} {padding state : α} {bits : List Bool}
    {first second : ReverseWalkRecord α}
    (hfirst : ReverseWalkSpec c padding state bits first)
    (hsecond : ReverseWalkSpec c padding state bits second) : first.stop = second.stop := by
  apply le_antisymm
  · by_contra hnot
    have hlt : second.stop < first.stop := by omega
    have hnone := hsecond.failed (hlt.trans_le hfirst.stop_le)
    have hsome := hfirst.edge second.stop hlt
    rw [hfirst.prefix_eq hsecond second.stop (by omega) le_rfl, hnone] at hsome
    cases hsome
  · by_contra hnot
    have hlt : first.stop < second.stop := by omega
    have hnone := hfirst.failed (hlt.trans_le hsecond.stop_le)
    have hsome := hsecond.edge first.stop hlt
    rw [← hfirst.prefix_eq hsecond first.stop le_rfl (by omega), hnone] at hsome
    cases hsome

/-- The local reverse-walk equations determine the complete padded record uniquely. -/
theorem ReverseWalkSpec.unique {c : α → α × Bool} {padding state : α} {bits : List Bool}
    {first second : ReverseWalkRecord α}
    (hfirst : ReverseWalkSpec c padding state bits first)
    (hsecond : ReverseWalkSpec c padding state bits second) : first = second := by
  have hstop := hfirst.stop_eq hsecond
  apply ReverseWalkRecord.ext hstop
  apply List.ext_getElem
  · exact hfirst.length.trans hsecond.length.symm
  · intro i hi hj
    have hget : first.states.getD i padding = second.states.getD i padding := by
      by_cases hbefore : i ≤ first.stop
      · exact hfirst.prefix_eq hsecond i hbefore (hstop ▸ hbefore)
      · rw [hfirst.padded i (by omega), hsecond.padded i (by omega)]
    simpa only [List.getD_eq_getElem first.states padding hi,
      List.getD_eq_getElem second.states padding hj] using hget

/-- Local validity is equivalent to being the computed padded reverse record. -/
theorem reverseWalkSpec_iff (c : α → α × Bool) (padding state : α) (bits : List Bool)
    (record : ReverseWalkRecord α) :
    ReverseWalkSpec c padding state bits record ↔ record = reverseRecord c padding state bits :=
  ⟨fun h => h.unique (reverseRecord_spec c padding state bits),
    fun h => h ▸ reverseRecord_spec c padding state bits⟩

end RangeAvoidance
