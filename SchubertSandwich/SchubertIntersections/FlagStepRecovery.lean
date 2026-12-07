import SchubertSandwich.SchubertIntersections.RankInvariants
import SchubertSandwich.FlagVarieties.TypeA.Permutations.AdjacentTranspositions
import SchubertSandwich.FlagVarieties.Foundations.Flags.StepRecovery

/-! # Recovering the penultimate flag of an ascending word

At an adjacent ascent, the reference cutoff is the smaller permutation value.
The rank conditions make its intersection unchanged at the next flag step,
and give a one-dimensional jump from the preceding step.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties FlagVarieties.Foundations Schubert Schubert.FinPermutation Module
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

private theorem stdSpan_finrank (q : Fin n) :
    finrank K ↥(stdSpan K n q.val) = q.val :=
  RingFlag.field_step_finrank (FlagScheme.standardRingFlag n K) q.castSucc

/-- At an ascent the middle step is the preceding step plus the next step's
intersection with the reference prefix at the smaller permutation value. -/
theorem cellFlag_recover_step (w : Equiv.Perm (Fin n)) (x : CellIndex w → K)
    (a : AdjacentPosition n) (ha : w a.left < w a.right) :
    ((cellFlag w x).step a.left.succ).toSubmodule =
      ((cellFlag w x).step a.left.castSucc).toSubmodule ⊔
        (((cellFlag w x).step a.right.succ).toSubmodule ⊓
          stdSpan K n ((w a.left).val + 1)) := by
  let q : Fin n := ⟨(w a.left).val + 1, by
    have := (w a.right).isLt
    have : (w a.left).val < (w a.right).val := ha
    omega⟩
  have hqleft : ¬ q ≤ w a.left := by
    change ¬ (w a.left).val + 1 ≤ (w a.left).val
    omega
  have hqright : q ≤ w a.right := ha
  have hr := bruhatRank_right_eq_left_add_ite w a q
  rw [ite_eq_left hqright] at hr
  have hM := Submodule.finrank_sup_add_finrank_inf_eq
    ((cellFlag w x).step a.left.succ).toSubmodule (stdSpan K n q.val)
  have hU := Submodule.finrank_sup_add_finrank_inf_eq
    ((cellFlag w x).step a.right.succ).toSubmodule (stdSpan K n q.val)
  rw [cellFlag_sum_finrank, RingFlag.field_step_finrank, stdSpan_finrank] at hM hU
  rw [hr] at hU
  simp only [Fin.val_succ, AdjacentPosition.right_val] at hM hU
  have hdim : finrank K ↥(((cellFlag w x).step a.left.succ).toSubmodule ⊓
      stdSpan K n q.val) = finrank K ↥(((cellFlag w x).step a.right.succ).toSubmodule ⊓
        stdSpan K n q.val) := by omega
  have hinter := intersection_eq_of_finrank
    ((cellFlag w x).step_mono (show a.left.succ ≤ a.right.succ from
      Nat.add_le_add_right a.left_lt_right.le 1)) hdim
  have hstep : finrank K ((cellFlag w x).step a.left.succ).toSubmodule =
      finrank K ((cellFlag w x).step a.left.castSucc).toSubmodule + 1 := by
    rw [RingFlag.field_step_finrank, RingFlag.field_step_finrank]
    rfl
  have hjump : finrank K ↥(((cellFlag w x).step a.left.succ).toSubmodule ⊓
      stdSpan K n q.val) = finrank K ↥(((cellFlag w x).step a.left.castSucc).toSubmodule ⊓
        stdSpan K n q.val) + 1 := by
    by_cases hz : a.left.val = 0
    · have hi : a.left.castSucc = 0 := Fin.ext hz
      rw [hi, (cellFlag w x).step_zero, bot_inf_eq, finrank_bot]
      have hfirst : bruhatRank w a.left q = 0 := by
        unfold bruhatRank
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have heq : i = a.left := Fin.ext (by have := hi.1; change i.val ≤ a.left.val at this; omega)
        exact hqleft (heq ▸ hi.2)
      rw [hfirst, Nat.add_zero] at hM
      omega
    · let b := AdjacentPosition.endingAt a.left (Nat.pos_of_ne_zero hz)
      have hb : b.right = a.left := Fin.ext (by
        simp only [b, AdjacentPosition.endingAt, AdjacentPosition.right]
        omega)
      have hbindex : b.left.succ = a.left.castSucc := Fin.ext (by
        simp only [b, AdjacentPosition.endingAt, Fin.val_succ, Fin.val_castSucc]
        omega)
      have hbefore := bruhatRank_right_eq_left_add_ite w b q
      rw [hb, ite_eq_right hqleft, Nat.add_zero] at hbefore
      have hL := Submodule.finrank_sup_add_finrank_inf_eq
        ((cellFlag w x).step b.left.succ).toSubmodule (stdSpan K n q.val)
      rw [cellFlag_sum_finrank, RingFlag.field_step_finrank, stdSpan_finrank,
        ← hbefore, hbindex] at hL
      have hbval := congrArg Fin.val hbindex
      simp only [Fin.val_succ, Fin.val_castSucc] at hbval
      simp only [Fin.val_castSucc] at hL
      omega
  exact recover_middle_step ((cellFlag w x).step_mono (by
    change a.left.val ≤ a.left.val + 1; omega)) hinter hstep hjump

end SchubertIntersections
