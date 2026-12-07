import SchubertSandwich.Permanents.ExactlyOnePairs

/-! # The cyclic order of each variable's endpoint pairs

The linking edge sends each pair to the next rank of the same variable, wrapping to zero.
Its inverse and its iterates recover all pairs of that variable.
-/

namespace Permanents.ClauseSystem

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- The preceding pair in the same variable's padded cyclic fibre. -/
def previousVariablePair (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (pair : system.VariablePair) : system.VariablePair :=
  ⟨pair.1, ⟨if pair.2.val = 0 then max (fibreCount system.var pair.1) 1 - 1 else pair.2.val - 1,
    by split_ifs <;> have := pair.2.isLt <;> omega⟩⟩

private theorem next_previous (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (pair : system.VariablePair) :
    system.nextVariablePair (system.previousVariablePair pair) = pair := by
  rcases pair with ⟨var, rank⟩
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Fin.ext
    change ((if rank.val = 0 then max (fibreCount system.var var) 1 - 1 else rank.val - 1) + 1) %
      max (fibreCount system.var var) 1 = rank.val
    have hsize : 0 < max (fibreCount system.var var) 1 :=
      lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)
    by_cases hzero : rank.val = 0
    · simp only [hzero, ↓reduceIte, Nat.sub_add_cancel hsize, Nat.mod_self]
    · simp only [hzero, ↓reduceIte, Nat.sub_add_cancel (Nat.pos_of_ne_zero hzero),
        Nat.mod_eq_of_lt rank.isLt]

private theorem previous_next (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (pair : system.VariablePair) :
    system.previousVariablePair (system.nextVariablePair pair) = pair := by
  rcases pair with ⟨var, rank⟩
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Fin.ext
    change (if (rank.val + 1) % max (fibreCount system.var var) 1 = 0 then
      max (fibreCount system.var var) 1 - 1 else
        (rank.val + 1) % max (fibreCount system.var var) 1 - 1) = rank.val
    by_cases hlast : rank.val + 1 = max (fibreCount system.var var) 1
    · simp only [hlast, Nat.mod_self, ↓reduceIte]
      omega
    · have hlt : rank.val + 1 < max (fibreCount system.var var) 1 := by
        have := rank.isLt
        omega
      simp only [Nat.mod_eq_of_lt hlt, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

/-- The linking edges form a permutation of the endpoint pairs, separately for each variable. -/
def variablePairCycle (system : ClauseSystem variableCount clauseCount occurrenceCount) :
    Equiv.Perm system.VariablePair where
  toFun := system.nextVariablePair
  invFun := system.previousVariablePair
  left_inv := previous_next system
  right_inv := next_previous system

/-- Starting at rank zero and advancing k times reaches rank k before the first wrap. -/
theorem nextVariablePair_iterate_zero
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (var : Fin variableCount)
    (steps : ℕ) : ∀ hsteps : steps < max (fibreCount system.var var) 1,
    (system.nextVariablePair)^[steps]
      ⟨var, ⟨0, lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩⟩ =
        ⟨var, ⟨steps, hsteps⟩⟩ := by
  induction steps with
  | zero => intro h; rfl
  | succ steps ih =>
      intro hsteps
      rw [Function.iterate_succ_apply', ih (Nat.lt_of_succ_lt hsteps)]
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Fin.ext
        exact Nat.mod_eq_of_lt hsteps

end Permanents.ClauseSystem
