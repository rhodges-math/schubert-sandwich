import SchubertSandwich.SchubertIntersections.MonkPaths
import Mathlib.Data.List.Sort

/-! # Removing the zero slots outside the descent list

A witness has one slot for each possible cut. The slots outside the ordered descent
list have two zero coordinates and act by the identity. Erasing those slots preserves
the endpoint and every path vertex at an active cut.
-/

namespace Sandwich

open SchubertIntersections
open Schubert.FinPermutation (MonkStep)

/-- The fixed-slot chain has identity transpositions outside the prescribed cuts. -/
def PaddedMonkChain {n : ℕ} (cuts : List (Fin (n - 1))) (u w : Equiv.Perm (Fin n))
    (slots : Fin (n - 1) → Fin n × Fin n) : Prop :=
  monkPathVertex u slots (n - 1) = w ∧
    (∀ cut ∈ cuts, MonkStep cut (monkPathVertex u slots cut.val) (slots cut)) ∧
    ∀ cut ∉ cuts, (slots cut).1.val = 0 ∧ (slots cut).2.val = 0

/-- Read just the transpositions at the specified cuts, in list order. -/
def compactMonkEdges {n : ℕ} (cuts : List (Fin (n - 1)))
    (slots : Fin (n - 1) → Fin n × Fin n) (i : Fin cuts.length) : Fin n × Fin n :=
  slots (cuts.get i)

private theorem foldl_filter_of_idle {α β : Type*} (f : α → β → α) (keep : β → Bool)
    (s : List β) (init : α) (hidle : ∀ e ∈ s, keep e = false → ∀ r, f r e = r) :
    s.foldl f init = (s.filter keep).foldl f init := by
  induction s generalizing init with
  | nil => rfl
  | cons head tail ih =>
      have htail := fun e he => hidle e (List.mem_cons_of_mem _ he)
      cases h : keep head
      · simp only [List.foldl_cons, List.filter_cons, h, Bool.false_eq_true, ite_false]
        rw [hidle head (List.mem_cons_self ..) h]
        exact ih init htail
      · simpa only [List.foldl_cons, List.filter_cons, h, ite_true] using ih (f init head) htail

private theorem sortedLT_finRange (n : ℕ) : (List.finRange n).SortedLT := by
  apply List.Pairwise.sortedLT
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [List.getElem_finRange]
  exact hij

private theorem mem_take_finRange {n j : ℕ} (a : Fin n) :
    a ∈ (List.finRange n).take j ↔ a.val < j := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [List.getElem_finRange] at he
    have hval := congrArg Fin.val he
    change i = a.val at hval
    omega
  · intro h
    have hi : a.val < (List.finRange n).length := by
      simpa only [List.length_finRange] using a.isLt
    refine ⟨a.val, ?_, ?_⟩
    · exact Nat.lt_min.mpr ⟨h, hi⟩
    · rw [List.getElem_finRange]
      exact Fin.ext rfl

private theorem cuts_get_strictMono {n : ℕ} {cuts : List (Fin (n - 1))}
    (hsorted : cuts.SortedLT) : StrictMono cuts.get := by
  exact hsorted

private theorem filtered_cuts_before {n : ℕ} {cuts : List (Fin (n - 1))}
    (hsorted : cuts.SortedLT) (i : Fin cuts.length) :
    ((List.finRange (n - 1)).take (cuts.get i).val).filter (fun j => decide (j ∈ cuts)) =
      cuts.take i.val := by
  have hstart : ((List.finRange (n - 1)).take (cuts.get i).val).Pairwise (· < ·) :=
    (sortedLT_finRange _).pairwise.take
  apply List.SortedLT.eq_of_mem_iff (hstart.filter _).sortedLT
    hsorted.pairwise.take.sortedLT
  intro j
  rw [List.mem_filter, decide_eq_true_eq, mem_take_finRange, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨hlt, hmem⟩
    obtain ⟨index, heq⟩ := List.mem_iff_get.mp hmem
    have hlt' : cuts.get index < cuts.get i := heq.symm ▸ hlt
    have hidx := (cuts_get_strictMono hsorted).lt_iff_lt.mp hlt'
    exact ⟨index.val, Nat.lt_min.mpr ⟨hidx, index.isLt⟩, heq⟩
  · rintro ⟨index, hindex, heq⟩
    let a : Fin cuts.length := ⟨index, (Nat.lt_min.mp hindex).2⟩
    have hlt : a < i := (Nat.lt_min.mp hindex).1
    exact ⟨heq ▸ cuts_get_strictMono hsorted hlt, List.mem_iff_get.mpr ⟨a, heq⟩⟩

private theorem filtered_cuts_all {n : ℕ} {cuts : List (Fin (n - 1))}
    (hsorted : cuts.SortedLT) :
    (List.finRange (n - 1)).filter (fun j => decide (j ∈ cuts)) = cuts := by
  apply List.SortedLT.eq_of_mem_iff ((sortedLT_finRange (n - 1)).pairwise.filter _).sortedLT
    hsorted
  intro j
  simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]

private theorem foldl_slots {n : ℕ} (cuts : List (Fin (n - 1)))
    (u : Equiv.Perm (Fin n)) (slots : Fin (n - 1) → Fin n × Fin n)
    (hzero : ∀ cut ∉ cuts, (slots cut).1.val = 0 ∧ (slots cut).2.val = 0)
    (j : ℕ) :
    monkPathVertex u slots j =
      (((List.finRange (n - 1)).take j).filter (fun cut => decide (cut ∈ cuts))).foldl
        (fun p cut => p * Equiv.swap (slots cut).1 (slots cut).2) u := by
  unfold monkPathVertex
  rw [show List.ofFn slots = (List.finRange (n - 1)).map slots by
    rw [List.finRange, List.map_ofFn]; rfl, ← List.map_take, List.foldl_map]
  apply foldl_filter_of_idle
  intro a _ ha p
  have h := hzero a (of_decide_eq_false ha)
  have heq : (slots a).1 = (slots a).2 := Fin.ext (h.1.trans h.2.symm)
  rw [heq, Equiv.swap_self]
  exact mul_one p

private theorem compact_path_fold {n : ℕ} (cuts : List (Fin (n - 1)))
    (u : Equiv.Perm (Fin n)) (slots : Fin (n - 1) → Fin n × Fin n) (i : ℕ) :
    monkPathVertex u (compactMonkEdges cuts slots) i =
      (cuts.take i).foldl (fun p cut => p * Equiv.swap (slots cut).1 (slots cut).2) u := by
  unfold monkPathVertex compactMonkEdges
  have hmap : (List.ofFn fun j => slots (cuts.get j)) = cuts.map slots := by
    calc
      _ = (List.ofFn cuts.get).map slots := by rw [List.map_ofFn]; rfl
      _ = cuts.map slots := by rw [List.ofFn_get]
  rw [hmap, ← List.map_take, List.foldl_map]

/-- At an active cut the full path's current permutation is the shortened path's current
permutation at the corresponding step. -/
theorem monkPathVertex_at_active {n : ℕ} {cuts : List (Fin (n - 1))}
    (hsorted : cuts.SortedLT) (u : Equiv.Perm (Fin n))
    (slots : Fin (n - 1) → Fin n × Fin n)
    (hzero : ∀ cut ∉ cuts, (slots cut).1.val = 0 ∧ (slots cut).2.val = 0)
    (i : Fin cuts.length) :
    monkPathVertex u slots (cuts.get i).val =
      monkPathVertex u (compactMonkEdges cuts slots) i.val := by
  rw [foldl_slots cuts u slots hzero, filtered_cuts_before hsorted i, compact_path_fold]

/-- Erasing every inactive cut leaves the final permutation unchanged. -/
theorem monkPathVertex_at_end {n : ℕ} {cuts : List (Fin (n - 1))}
    (hsorted : cuts.SortedLT) (u : Equiv.Perm (Fin n))
    (slots : Fin (n - 1) → Fin n × Fin n)
    (hzero : ∀ cut ∉ cuts, (slots cut).1.val = 0 ∧ (slots cut).2.val = 0) :
    monkPathVertex u slots (n - 1) =
      monkPathVertex u (compactMonkEdges cuts slots) cuts.length := by
  rw [foldl_slots cuts u slots hzero, List.take_of_length_le (by rw [List.length_finRange]),
    filtered_cuts_all hsorted, compact_path_fold, List.take_length]

end Sandwich
