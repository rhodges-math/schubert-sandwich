import SchubertSandwich.AlgebraicAlgorithms.Algebra.FirstPassingSchedule

/-! # An exact one-hot flag at the verified first passing index -/

namespace RelativizedClasses

/-- Knowing the first passing index suffices to read every bit of its mask. -/
theorem firstPassingSchedule_single {q : ℕ} (flags : Fin (2 ^ q) → Bool) (first : Fin (2 ^ q))
    (hfirst : flags first = true) (hbefore : ∀ i : Fin (2 ^ q), i.val < first.val → flags i = false)
    (i : Fin (2 ^ q)) :
    (firstPassingSchedule q).circuit.eval flags i = decide (i = first) := by
  rw [firstPassingSchedule_eval]
  by_cases same : i = first
  · subst i
    have hnone : ¬ ∃ j : Fin (2 ^ q), j.val < first.val ∧ flags j = true := by
      rintro ⟨j, hj, ht⟩
      rw [hbefore j hj] at ht
      exact Bool.false_ne_true ht
    simp only [hfirst, decide_eq_false hnone, Bool.not_false, Bool.and_self, decide_true]
  · have hne : i.val ≠ first.val := fun h => same (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [same, hbefore i h]
    · have hex : ∃ j : Fin (2 ^ q), j.val < i.val ∧ flags j = true :=
        ⟨first, h, hfirst⟩
      rw [decide_eq_true hex, decide_eq_false same, Bool.not_true, Bool.and_false]

end RelativizedClasses
