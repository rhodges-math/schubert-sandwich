import SchubertSandwich.Permanents.ValiantOccurrenceRanks
import SchubertSandwich.Encodings.BoundedSortingQuery

/-! # Finding the next occurrence with a specified label -/

namespace Permanents

open Complexity LinearProgramming

/-- Find the first occurrence with the prescribed label from the start, or return the bound. -/
def nextFibreOccurrence (bound : ℕ) (label : ℕ → ℕ) (wanted start : ℕ) : ℕ :=
  firstIdx (fun j => start ≤ j ∧ label j = wanted) bound

/-- The starting index, occurrence label and bound determine a polynomial-time search. -/
theorem nextFibreOccurrence_unary {B W S : List Bool → ℕ} {L : List Bool → ℕ → ℕ}
    (hB : UnaryFn B) (hW : UnaryFn W) (hS : UnaryFn S)
    (hL : UnaryFn (fun wire => L (pairFst wire) (pairSnd wire).length)) :
    UnaryFn (fun z => nextFibreOccurrence (B z) (L z) (W z) (S z)) := by
  apply UnaryFn.firstIdx_of_iff hB
    ((FPPred.le (hS.comp pairFst_mem_FP) UnaryFn.index).and
      (FPPred.eq hL (hW.comp pairFst_mem_FP)))
  intro z j _
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

private theorem nextFibreOccurrence_eq {m start wanted j : ℕ} {label : ℕ → ℕ}
    (hj : j < m) (hstart : start ≤ j) (hlabel : label j = wanted)
    (hfirst : ∀ k < j, start ≤ k → label k ≠ wanted) :
    nextFibreOccurrence m label wanted start = j := by
  unfold nextFibreOccurrence
  apply le_antisymm
  · exact le_of_not_gt fun h => not_of_lt_firstIdx h ⟨hstart, hlabel⟩
  · by_contra! h
    have hk := firstIdx_spec (h.trans hj)
    exact hfirst _ h hk.1 hk.2

private theorem nextFibreOccurrence_eq_bound {m start wanted : ℕ} {label : ℕ → ℕ}
    (hnone : ∀ k < m, start ≤ k → label k ≠ wanted) :
    nextFibreOccurrence m label wanted start = m := by
  unfold nextFibreOccurrence
  apply le_antisymm firstIdx_le
  exact le_of_not_gt fun h => by
    obtain ⟨k, hk, hstart, hlabel⟩ := firstIdx_lt_iff.mp h
    exact hnone k hk hstart hlabel

/-- The index at a prescribed rank in a fibre, with the ambient bound as sentinel. -/
def fibreOccurrenceAt {m n : ℕ} (label : Fin m → Fin n) (v : Fin n) (rank : ℕ) : ℕ :=
  if h : rank < fibreCount label v then ((fibreRankEquiv label v).symm ⟨rank, h⟩).val.val
  else m

/-- An occurrence index is within the ambient bound exactly when its fibre rank exists. -/
theorem fibreOccurrenceAt_lt_iff {m n : ℕ} (label : Fin m → Fin n) (v : Fin n) (rank : ℕ) :
    fibreOccurrenceAt label v rank < m ↔ rank < fibreCount label v := by
  by_cases h : rank < fibreCount label v
  · rw [fibreOccurrenceAt, dite_eq_left h]
    exact ⟨fun _ => h, fun _ => ((fibreRankEquiv label v).symm ⟨rank, h⟩).val.isLt⟩
  · rw [fibreOccurrenceAt, dite_eq_right h]
    exact ⟨fun hc => (Nat.lt_irrefl _ hc).elim, fun hc => (h hc).elim⟩

private theorem fibreRankEquiv_strictMono {m n : ℕ} (label : Fin m → Fin n) (v : Fin n) :
    StrictMono (fibreRankEquiv label v) := by
  let S := Finset.univ.filter fun k => label k = v
  intro i j hij
  exact (S.orderIsoOfFin rfl).symm.strictMono (show
    (⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.prop⟩⟩ : S) <
      ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.prop⟩⟩ from hij)

private theorem nextFibreOccurrence_eq_rank {m n : ℕ} (label : Fin m → Fin n)
    (raw : ℕ → ℕ) (hraw : ∀ j : Fin m, raw j.val = (label j).val)
    (v : Fin n) (start rank : ℕ)
    (hlower : ∀ j : {j : Fin m // label j = v},
      start ≤ j.val.val ↔ rank ≤ (fibreRankEquiv label v j).val) :
    nextFibreOccurrence m raw v.val start = fibreOccurrenceAt label v rank := by
  let e := fibreRankEquiv label v
  by_cases hr : rank < fibreCount label v
  · let k := e.symm ⟨rank, hr⟩
    have he : (e k).val = rank := congrArg Fin.val (e.apply_symm_apply ⟨rank, hr⟩)
    rw [fibreOccurrenceAt, dite_eq_left hr]
    refine nextFibreOccurrence_eq k.val.isLt ((hlower k).mpr he.ge)
      ((hraw k.val).trans (congrArg Fin.val k.prop)) ?_
    intro j hj hjstart hjlabel
    let J : Fin m := ⟨j, hj.trans k.val.isLt⟩
    have hJ : label J = v := Fin.ext ((hraw J).symm.trans hjlabel)
    have hlt : e (⟨J, hJ⟩ : {i // label i = v}) < e k :=
      fibreRankEquiv_strictMono label v hj
    have hle := (hlower ⟨J, hJ⟩).mp hjstart
    change (e (⟨J, hJ⟩ : {i // label i = v})).val < (e k).val at hlt
    change rank ≤ (e (⟨J, hJ⟩ : {i // label i = v})).val at hle
    omega
  · rw [fibreOccurrenceAt, dite_eq_right hr]
    apply nextFibreOccurrence_eq_bound
    intro j hj hstart hjlabel
    let J : Fin m := ⟨j, hj⟩
    have hJ : label J = v := Fin.ext ((hraw J).symm.trans hjlabel)
    have hle := (hlower ⟨J, hJ⟩).mp hstart
    have hlt := (e ⟨J, hJ⟩).isLt
    omega

/-- A search from zero finds the rank-zero member of the fibre, or the sentinel. -/
theorem nextFibreOccurrence_first {m n : ℕ} (label : Fin m → Fin n)
    (raw : ℕ → ℕ) (hraw : ∀ j : Fin m, raw j.val = (label j).val) (v : Fin n) :
    nextFibreOccurrence m raw v.val 0 = fibreOccurrenceAt label v 0 :=
  nextFibreOccurrence_eq_rank label raw hraw v 0 0 fun _ => ⟨fun _ => Nat.zero_le _, fun _ =>
    Nat.zero_le _⟩

/-- A search past a known occurrence finds exactly its successor in the same fibre. -/
theorem nextFibreOccurrence_succ {m n : ℕ} (label : Fin m → Fin n)
    (raw : ℕ → ℕ) (hraw : ∀ j : Fin m, raw j.val = (label j).val) (j : Fin m) :
    nextFibreOccurrence m raw (label j).val (j.val + 1) =
      fibreOccurrenceAt label (label j) (fibreRank label j + 1) := by
  apply nextFibreOccurrence_eq_rank label raw hraw
  intro k
  let i : {i // label i = label j} := ⟨j, rfl⟩
  have hi := fibreRankEquiv_apply label (label j) i
  change (fibreRankEquiv label (label j) i).val = fibreRank label j at hi
  have horder := (fibreRankEquiv_strictMono label (label j)).lt_iff_lt (a := i) (b := k)
  change (fibreRankEquiv label (label j) i).val <
    (fibreRankEquiv label (label j) k).val ↔ j.val < k.val.val at horder
  rw [hi] at horder
  omega

end Permanents
