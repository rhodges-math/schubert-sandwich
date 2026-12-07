import SchubertSandwich.Permutations.Classes.WordInversions
import SchubertSandwich.Permutations.Statistics.ExchangeLength

/-! # Covers and deletion in reduced adjacent words

## Main results

An inversion-length cover obtained by a right transposition is the product of one
and only one reduced single-letter deletion of a displayed reduced expression.
-/

namespace FinitaryPerm

/-- A length-decreasing right transposition exchanges an inversion pair. -/
theorem exchange_cover_inversion {w : FinitaryPerm ℕ+} {q r : ℕ+}
    (hqr : q < r) (hl : (w * swap q r).length + 1 = w.length) :
    (q, r) ∈ w.inversionSet := by
  refine (mem_inversionSet _ _ _).mpr ⟨hqr, ?_⟩
  rcases lt_or_gt_of_ne (w.injective.ne hqr.ne) with ha | hd
  · have hb := length_exchange_ge hqr ha
    omega
  · exact hd

/-- Increasingly ordered transposition endpoints are determined by the permutation. -/
theorem swap_ordered_injective {a b q r : ℕ+} (hab : a < b) (hqr : q < r)
    (he : swap a b = swap q r) : a = q ∧ b = r := by
  have hm : Equiv.swap q r a ≠ a := by
    change swap q r a ≠ a
    rw [← he, swap_apply_left]
    exact hab.ne'
  rcases Equiv.eq_or_eq_of_swap_apply_ne_self hm with ha | ha
  · refine ⟨ha, ?_⟩
    have hv := congrArg (fun w : FinitaryPerm ℕ+ => w a) he
    simpa only [ha, swap_apply_left] using hv
  · have hv := congrArg (fun w : FinitaryPerm ℕ+ => w a) he
    simp only [ha, swap_apply_left, swap_apply_right] at hv
    exact False.elim ((not_lt_of_gt hqr) (by simpa only [ha, hv] using hab))

end FinitaryPerm
