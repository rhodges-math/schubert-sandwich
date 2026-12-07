import SchubertSandwich.AlgebraicAlgorithms.Algebra.PrefixCountSchedule
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.FilteredIndex

/-! # Prefix counts identify the source slot of each compacted output -/

namespace RelativizedClasses

open scoped BigOperators

/-- Prefix ranks equal the length of the corresponding filtered list prefix. -/
theorem prefixFlagCount_eq_length {n : ℕ} (flags : Fin n → Bool) (i : Fin n) :
    prefixFlagCount flags i = (((List.ofFn flags).take i.val).filter id).length := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [prefixFlagCount]
    · rw [prefixFlagCount, Fin.sum_univ_succ, List.ofFn_succ, Fin.val_succ, List.take_succ_cons]
      simp only [Fin.val_zero, Nat.zero_lt_succ, true_and, Fin.val_succ, Nat.add_lt_add_iff_right]
      change (if flags 0 = true then 1 else 0) +
        prefixFlagCount (fun j => flags j.succ) i =
        ((flags 0 :: ((List.ofFn fun j => flags j.succ).take i.val)).filter id).length
      rw [ih]
      cases flags 0 <;> simp [Nat.add_comm]

/-- A prefix rank never wraps in the encoded count word. -/
theorem prefixFlagCount_lt_word {q : ℕ} (flags : Fin (2 ^ q) → Bool) (i : Fin (2 ^ q)) :
    prefixFlagCount flags i < 2 ^ (2 ^ q) := by
  have hr : prefixFlagCount flags i ≤ i.val :=
    (prefixFlagCount_eq_length flags i).trans_le
      (List.length_filter_le _ _ |>.trans (by simp))
  exact (hr.trans i.isLt.le).trans_lt Nat.lt_two_pow_self

/-- A modular count differs from the requested rank precisely when some bit differs. -/
theorem prefixFlagCount_bit_ne_iff {q : ℕ} (flags : Fin (2 ^ q) → Bool) (i rank : Fin (2 ^ q)) :
    (∃ bit : Fin (2 ^ q),
      modularBit (prefixFlagCount flags i : ZMod (2 ^ (2 ^ q))) bit ≠ rank.val.testBit bit.val) ↔
      prefixFlagCount flags i ≠ rank.val := by
  have hcount := prefixFlagCount_lt_word flags i
  have hrank : rank.val < 2 ^ (2 ^ q) := rank.isLt.trans Nat.lt_two_pow_self
  have bits (j : Fin (2 ^ q)) :
      modularBit (prefixFlagCount flags i : ZMod (2 ^ (2 ^ q))) j =
      (prefixFlagCount flags i).testBit j.val := modularBit_natCast _ j
  simp only [bits]
  constructor
  · rintro ⟨j, hj⟩ h
    exact hj (congrArg (fun n => n.testBit j.val) h)
  · intro h
    by_contra hn
    push Not at hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 2 ^ q
    · exact hn ⟨j, hj⟩
    · have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hj)
      rw [Nat.testBit_lt_two_pow (hcount.trans_le bound), Nat.testBit_lt_two_pow
        (hrank.trans_le bound)]

/-- Present the flag count as a prefix count of its original list. -/
theorem prefixFlagCount_of_predicate {A : Type*} {n : ℕ} (payload : Fin n → A) (p : A → Bool)
    (i : Fin n) :
    prefixFlagCount (fun j => p (payload j)) i = (((List.ofFn payload).take i.val).filter
      p).length := by
  have hlist :
      (List.ofFn (fun j => p (payload j))) = (List.ofFn payload).map p := by
    rw [List.map_ofFn]
    rfl
  rw [prefixFlagCount_eq_length, hlist, ← List.map_take, List.filter_map, List.length_map]
  rfl

/-- The selected source of a valid rank carries the same payload as the corresponding
item of the stable filter. -/
theorem prefixFlagCount_getD {A : Type*} {n : ℕ} (payload : Fin n → A) (p : A → Bool)
    (i : Fin n) (pass : p (payload i) = true) (default : A) :
    ((List.ofFn payload).filter p).getD (prefixFlagCount (fun j => p (payload j)) i) default =
      payload i := by
  rw [prefixFlagCount_of_predicate]
  exact (getD_filter_prefixCount p (List.ofFn payload) i.val
    (by rw [List.length_ofFn]; exact i.isLt)
    (by rwa [List.getElem_ofFn]) default).trans (List.getElem_ofFn _)

end RelativizedClasses
