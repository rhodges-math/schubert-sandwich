import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Infix
import Mathlib.Tactic

/-! # The interval endpoint word

Natural labels are one based. A dot is represented by `none`. Each left
block ends with one dot per unit of capacity, and each right block ends
with one dot.
-/

namespace Sandwich

open scoped BigOperators

private def labelsAt {S J : ℕ} (endpoint : Fin J → Fin S) (site : Fin S) :
    List (Option ℕ) :=
  ((List.finRange J).filter (fun job => decide (endpoint job = site))).map
    (fun job => some (job.val + 1))

/-- The jobs starting at a site in increasing order, followed by its required dots. -/
def intervalLeftWord {S J : ℕ} (r : ℕ) (left : Fin J → Fin S) (site : Fin S) :
    List (Option ℕ) :=
  labelsAt left site ++ List.replicate r none

/-- The jobs ending at a site in increasing order, followed by one dot. -/
def intervalRightWord {S J : ℕ} (right : Fin J → Fin S) (site : Fin S) :
    List (Option ℕ) :=
  labelsAt right site ++ [none]

private def intervalWordBefore {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S) (s : ℕ) :
    List (Option ℕ) :=
  ((List.finRange S).take s).flatMap
    (fun site => intervalLeftWord r left site ++ intervalRightWord right site)

/-- Concatenate the left and right words of all sites in order. -/
def intervalEndpointWord {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S) :
    List (Option ℕ) :=
  intervalWordBefore r left right S

/-- The cut is the one-based position at the end of the left word. -/
def intervalWordCut {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S) (site : Fin S) : ℕ :=
  (intervalWordBefore r left right site.val).length + (intervalLeftWord r left site).length

/-- The one-based position of a job in its initial left word. -/
def intervalWordOpening {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S) (job : Fin J) : ℕ :=
  let site := left job
  (intervalWordBefore r left right site.val).length +
    (intervalLeftWord r left site).idxOf (some (job.val + 1)) + 1

/-- The one-based position of a job in its final right word. -/
def intervalWordClosing {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S) (job : Fin J) : ℕ :=
  let site := right job
  intervalWordCut r left right site + (intervalRightWord right site).idxOf (some (job.val + 1)) + 1

private theorem before_prefix {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S) {p q : ℕ}
    (h : p ≤ q) : intervalWordBefore r left right p <+: intervalWordBefore r left right q :=
  (List.take_prefix_take_left h).flatMap _

private theorem before_succ {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S)
    (site : Fin S) :
    intervalWordBefore r left right (site.val + 1) =
      intervalWordBefore r left right site.val ++
        (intervalLeftWord r left site ++ intervalRightWord right site) := by
  unfold intervalWordBefore
  have hs : site.val < (List.finRange S).length := by simp
  rw [List.take_succ_eq_append_getElem hs, List.flatMap_append, List.flatMap_singleton]
  have hv : (List.finRange S)[site.val] = site := by simp
  rw [hv]

private theorem label_mem {S J : ℕ} (endpoint : Fin J → Fin S) (job : Fin J) :
    some (job.val + 1) ∈ labelsAt endpoint (endpoint job) := by
  apply List.mem_map.mpr
  exact ⟨job, by simp, rfl⟩

private theorem opening_idx_lt {S J : ℕ} (r : ℕ) (left : Fin J → Fin S) (job : Fin J) :
    (intervalLeftWord r left (left job)).idxOf (some (job.val + 1)) <
      (intervalLeftWord r left (left job)).length :=
  List.idxOf_lt_length_iff.mpr (List.mem_append_left _ (label_mem left job))

private theorem closing_idx_lt {S J : ℕ} (right : Fin J → Fin S) (job : Fin J) :
    (intervalRightWord right (right job)).idxOf (some (job.val + 1)) <
      (intervalRightWord right (right job)).length :=
  List.idxOf_lt_length_iff.mpr (List.mem_append_left _ (label_mem right job))

private theorem ordinary_cut_bounds {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S)
    (site : Fin S) :
    (intervalWordBefore r left right site.val).length + r ≤ intervalWordCut r left right site ∧
    intervalWordCut r left right site + 1 ≤
      (intervalWordBefore r left right (site.val + 1)).length := by
  rw [before_succ]
  simp only [intervalWordCut, intervalLeftWord, intervalRightWord, List.length_append,
    List.length_replicate, List.length_singleton]
  omega

/-- The job endpoints cross exactly the cuts in its allowed interval. -/
theorem intervalEndpointWord_siteLayout {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S)
    (job : Fin J) (site : Fin S) :
    intervalWordOpening r left right job ≤ intervalWordCut r left right site ∧
      intervalWordCut r left right site < intervalWordClosing r left right job ↔
    left job ≤ site ∧ site ≤ right job := by
  have hopen : intervalWordOpening r left right job ≤ intervalWordCut r left right (left job) := by
    have hidx := opening_idx_lt r left job
    dsimp only [intervalWordOpening, intervalWordCut]
    omega
  have hclose : intervalWordClosing r left right job ≤
      (intervalWordBefore r left right ((right job).val + 1)).length := by
    rw [before_succ]
    have hidx := closing_idx_lt right job
    simp only [intervalWordClosing, intervalWordCut, List.length_append]
    omega
  have ho : intervalWordOpening r left right job ≤ intervalWordCut r left right site ↔
      left job ≤ site := by
    constructor
    · intro h
      by_contra hn
      have hp := (before_prefix r left right (p := site.val + 1) (q := (left job).val)
        (by have : site.val < (left job).val := Nat.lt_of_not_ge hn; omega)).length_le
      have hk := (ordinary_cut_bounds r left right site).2
      dsimp only [intervalWordOpening] at h
      omega
    · intro h
      rcases lt_or_eq_of_le h with hlt | he
      · have hp := (before_prefix r left right (p := (left job).val + 1) (q := site.val)
          (Nat.succ_le_of_lt hlt)).length_le
        have hk := (ordinary_cut_bounds r left right (left job)).2
        have hsite := (ordinary_cut_bounds r left right site).1
        omega
      · rwa [← he]
  have hc : intervalWordCut r left right site < intervalWordClosing r left right job ↔
      site ≤ right job := by
    constructor
    · intro h
      by_contra hn
      have hp := (before_prefix r left right (p := (right job).val + 1) (q := site.val)
        (by have : (right job).val < site.val := Nat.lt_of_not_ge hn; omega)).length_le
      have hk := (ordinary_cut_bounds r left right site).1
      omega
    · intro h
      rcases lt_or_eq_of_le h with hlt | he
      · have hp := (before_prefix r left right (p := site.val + 1) (q := (right job).val)
          (Nat.succ_le_of_lt hlt)).length_le
        have hk := (ordinary_cut_bounds r left right site).2
        have hr := (ordinary_cut_bounds r left right (right job)).1
        dsimp only [intervalWordClosing]
        omega
      · rw [he, intervalWordClosing]
        omega
  exact and_congr ho hc

/-- Every successive site begins past the right word and its left word has at least r dots. -/
theorem intervalEndpointWord_cutSpacing {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S)
    {p q : Fin S} (h : p < q) :
    intervalWordCut r left right p + (r + 1) ≤ intervalWordCut r left right q := by
  have hp := (ordinary_cut_bounds r left right p).2
  have hq := (ordinary_cut_bounds r left right q).1
  have hprefix := (before_prefix r left right (p := p.val + 1) (q := q.val)
    (Nat.succ_le_of_lt h)).length_le
  omega

/-- The gap between successive cuts is the length of the intervening two words. -/
theorem intervalEndpointWord_consecutiveCuts {S J : ℕ} (r : ℕ)
    (left right : Fin J → Fin S) {p q : Fin S} (h : q.val = p.val + 1) :
    intervalWordCut r left right q - intervalWordCut r left right p =
      (intervalRightWord right p).length + (intervalLeftWord r left q).length ∧
    r + 1 ≤ intervalWordCut r left right q - intervalWordCut r left right p := by
  have hspace := intervalEndpointWord_cutSpacing r left right (p := p) (q := q) (by
    change p.val < q.val
    omega)
  have hbefore : intervalWordBefore r left right q.val =
      intervalWordBefore r left right p.val ++
        (intervalLeftWord r left p ++ intervalRightWord right p) := by
    rw [h, before_succ]
  constructor
  · simp only [intervalWordCut, hbefore, List.length_append]
    omega
  · omega

private theorem label_fibre_length_sum {S J : ℕ} (endpoint : Fin J → Fin S)
    (jobs : List (Fin J)) :
    (∑ site : Fin S, (jobs.filter (fun job => decide (endpoint job = site))).length) =
      jobs.length := by
  induction jobs with
  | nil => simp
  | cons job jobs ih =>
    have hc (site : Fin S) :
        ((job :: jobs).filter fun j => decide (endpoint j = site)).length =
          (jobs.filter fun j => decide (endpoint j = site)).length +
            if endpoint job = site then 1 else 0 := by
      by_cases he : endpoint job = site <;> simp [he]
    simp only [hc, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      List.length_cons]

private theorem label_count {S J : ℕ} (endpoint : Fin J → Fin S)
    (job : Fin J) (site : Fin S) :
    (labelsAt endpoint site).count (some (job.val + 1)) =
      if endpoint job = site then 1 else 0 := by
  by_cases he : endpoint job = site
  · subst site
    rw [ite_eq_left rfl]
    apply List.count_eq_one_of_mem _ (label_mem endpoint job)
    unfold labelsAt
    have hinj : Function.Injective (fun j : Fin J => some (j.val + 1)) := by
      intro a b hab
      apply Fin.ext
      have h := Option.some.inj hab
      omega
    exact ((List.nodup_finRange J).filter _).map hinj
  · rw [ite_eq_right he]
    apply List.count_eq_zero_of_not_mem
    intro hm
    obtain ⟨j, hj, hl⟩ := List.mem_map.mp hm
    have h : j = job := Fin.ext (by have hv := Option.some.inj hl; omega)
    subst j
    exact he (of_decide_eq_true (List.mem_filter.mp hj).2)

private theorem endpoint_word_full {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S) :
    intervalEndpointWord r left right = (List.finRange S).flatMap
      (fun site => intervalLeftWord r left site ++ intervalRightWord right site) := by
  unfold intervalEndpointWord intervalWordBefore
  rw [List.take_of_length_le (by simp)]

private theorem endpointWord_length {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S) :
    (intervalEndpointWord r left right).length = 2 * J + (r + 1) * S := by
  rw [endpoint_word_full, List.length_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  simp only [intervalLeftWord, intervalRightWord, labelsAt, List.length_append,
    List.length_map, List.length_replicate, List.length_singleton, Finset.sum_add_distrib,
    label_fibre_length_sum, List.length_finRange, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

private theorem endpointWord_count {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S)
    (job : Fin J) : (intervalEndpointWord r left right).count (some (job.val + 1)) = 2 := by
  rw [endpoint_word_full, List.count_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  simp [intervalLeftWord, intervalRightWord, List.count_replicate,
    label_count, Finset.sum_add_distrib]

private theorem get_of_prefix {α : Type*} {u v : List α} (h : u <+: v) {i : ℕ}
    (hi : i < u.length) : v[i]? = u[i]? := by
  obtain ⟨s, hs⟩ := h
  rw [← hs, List.getElem?_append_left hi]

private theorem endpointWord_at_opening {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S)
    (job : Fin J) :
    (intervalEndpointWord r left right)[intervalWordOpening r left right job - 1]? =
      some (some (job.val + 1)) := by
  let p := left job
  let pre := intervalWordBefore r left right p.val
  let i := (intervalLeftWord r left p).idxOf (some (job.val + 1))
  have hi : i < (intervalLeftWord r left p).length := opening_idx_lt r left job
  have hpref : pre ++ (intervalLeftWord r left p ++ intervalRightWord right p) <+:
      intervalEndpointWord r left right := by
    rw [← before_succ]
    exact before_prefix r left right (Nat.succ_le_of_lt p.isLt)
  have he : intervalWordOpening r left right job - 1 = pre.length + i := by
    dsimp only [intervalWordOpening]
    exact Nat.add_sub_cancel _ _
  rw [he, get_of_prefix hpref (by simp only [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]
  exact List.getElem?_idxOf (List.mem_append_left _ (label_mem left job))

private theorem endpointWord_at_closing {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S)
    (job : Fin J) :
    (intervalEndpointWord r left right)[intervalWordClosing r left right job - 1]? =
      some (some (job.val + 1)) := by
  let p := right job
  let pre := intervalWordBefore r left right p.val
  let i := (intervalRightWord right p).idxOf (some (job.val + 1))
  have hi : i < (intervalRightWord right p).length := closing_idx_lt right job
  have hpref : (pre ++ intervalLeftWord r left p) ++ intervalRightWord right p <+:
      intervalEndpointWord r left right := by
    rw [List.append_assoc, ← before_succ]
    exact before_prefix r left right (Nat.succ_le_of_lt p.isLt)
  have he : intervalWordClosing r left right job - 1 =
      (pre ++ intervalLeftWord r left p).length + i := by
    simp only [intervalWordClosing, intervalWordCut, List.length_append, Nat.add_sub_cancel]
    rfl
  rw [he, get_of_prefix hpref (by simp only [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact List.getElem?_idxOf (List.mem_append_left _ (label_mem right job))

/-- The word has the prescribed length and carries each label once at each of its two endpoints. -/
theorem intervalEndpointWord_spec {S J : ℕ} (r : ℕ) (left right : Fin J → Fin S)
    (horder : ∀ j, left j ≤ right j) :
    (intervalEndpointWord r left right).length = 2 * J + (r + 1) * S ∧
    ∀ j, (intervalEndpointWord r left right).count (some (j.val + 1)) = 2 ∧
      intervalWordOpening r left right j < intervalWordClosing r left right j ∧
      (intervalEndpointWord r left right)[intervalWordOpening r left right j - 1]? =
        some (some (j.val + 1)) ∧
      (intervalEndpointWord r left right)[intervalWordClosing r left right j - 1]? =
        some (some (j.val + 1)) := by
  refine ⟨endpointWord_length r left right, fun j =>
    ⟨endpointWord_count r left right j, ?_, endpointWord_at_opening r left right j,
      endpointWord_at_closing r left right j⟩⟩
  have h := (intervalEndpointWord_siteLayout r left right j (left j)).mpr
    ⟨le_rfl, horder j⟩
  exact h.1.trans_lt h.2

/-- The word, cut positions and endpoint positions for the four-job example. -/
theorem intervalEndpointWord_example :
    let left : Fin 4 → Fin 2 := ![0, 0, 0, 1]
    let right : Fin 4 → Fin 2 := ![0, 1, 1, 1]
    intervalEndpointWord 2 left right =
      [some 1, some 2, some 3, none, none, some 1, none, some 4, none, none,
        some 2, some 3, some 4, none] ∧
    intervalWordCut 2 left right 0 = 5 ∧ intervalWordCut 2 left right 1 = 10 ∧
    intervalWordOpening 2 left right 1 = 2 ∧ intervalWordClosing 2 left right 1 = 11 ∧
    intervalWordOpening 2 left right 0 = 1 ∧ intervalWordClosing 2 left right 0 = 6 := by decide

end Sandwich
