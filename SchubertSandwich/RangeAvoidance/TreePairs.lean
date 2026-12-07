import SchubertSandwich.RangeAvoidance.TreeLocal
import SchubertSandwich.RangeAvoidance.FailureRecord
import SchubertSandwich.RangeAvoidance.Iteration
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The complete tree enumerating all ordered bit-label pairs

At height `2m + 1`, the first `2m` address bits name an ordered pair of
`m`-bit labels. The final address bit selects its left or right member.
If the whole tree completed, the two-output map would therefore be surjective,
contradicting finite cardinality when `m > 0`.
-/

namespace RangeAvoidance

/-- The prescribed leaf label: the final bit selects a half of the preceding address. -/
def pairTreeLeaf (m : ℕ) (path : List Bool) : List.Vector Bool m :=
  List.Vector.ofFn fun i =>
    path.getD (if path.getD (2 * m) false then m + i.val else i.val) false

/-- The two leaves below a pair's concatenated address are precisely that ordered pair. -/
theorem pairTreeLeaf_pair (m : ℕ) (a b : List.Vector Bool m) (turn : Bool) :
    pairTreeLeaf m ((a.toList ++ b.toList) ++ [turn]) = if turn then b else a := by
  have hlen : (a.toList ++ b.toList).length = 2 * m := by
    simp only [List.length_append, a.toList_length, b.toList_length]
    omega
  have hlast : ((a.toList ++ b.toList) ++ [turn]).getD (2 * m) false = turn := by
    rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
    rfl
  cases turn with
  | false =>
    apply List.Vector.ext
    intro i
    simp only [pairTreeLeaf, List.Vector.get_ofFn, hlast, Bool.false_eq_true, ↓reduceIte]
    rw [List.getD_append _ _ _ _ (by rw [hlen]; omega),
      List.getD_append _ _ _ _ (by simpa only [a.toList_length] using i.isLt),
      List.getD_eq_getElem _ _ (by simpa only [a.toList_length] using i.isLt)]
    rfl
  | true =>
    apply List.Vector.ext
    intro i
    simp only [pairTreeLeaf, List.Vector.get_ofFn, hlast, ↓reduceIte]
    rw [List.getD_append _ _ _ _ (by rw [hlen]; omega),
      List.getD_append_right _ _ _ _ (by rw [a.toList_length]; omega),
      a.toList_length, Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by simpa only [b.toList_length] using i.isLt)]
    rfl

/-- Bottom adjacent leaf pairs enumerate every ordered pair of `m`-bit labels. -/
theorem pairTreeLeaf_enumerates (m : ℕ) (a b : List.Vector Bool m) :
    ∃ p : List Bool, p.length = 2 * m ∧
      pairTreeLeaf m (p ++ [false]) = a ∧ pairTreeLeaf m (p ++ [true]) = b := by
  refine ⟨a.toList ++ b.toList, ?_, ?_, ?_⟩
  · simp only [List.length_append, a.toList_length, b.toList_length]
    omega
  · simpa only [Bool.false_eq_true, ↓reduceIte] using pairTreeLeaf_pair m a b false
  · simpa only [↓reduceIte] using pairTreeLeaf_pair m a b true

/-- A completed tree whose bottom pairs cover every output forces surjectivity. -/
theorem treeComplete_surjective {α : Type*} [Fintype α] [LinearOrder α]
    (D : α → α × α) (leaf : List Bool → α) (h : ℕ)
    (hpairs : ∀ a b, ∃ p : List Bool, p.length + 1 = h ∧
      leaf (p ++ [false]) = a ∧ leaf (p ++ [true]) = b)
    (root : α) (hroot : treeValid D leaf h (.complete root)) : Function.Surjective D := by
  intro ⟨a, b⟩
  obtain ⟨p, hp, ha, hb⟩ := hpairs a b
  have hleaves := (treeComplete_iff_local D leaf h root).mp hroot |>.1
  have hl := hleaves (p ++ [false]) (by simpa using hp)
  have hr := hleaves (p ++ [true]) (by simpa using hp)
  rw [treeDescend_append, ha] at hl
  rw [treeDescend_append, hb] at hr
  exact ⟨treeDescend D root p, Prod.ext hl hr⟩

/-- For positive bit length the pair-enumerating tree cannot finish successfully. -/
theorem pairTree_not_complete {m : ℕ} (hm : 0 < m)
    (D : List.Vector Bool m → List.Vector Bool m × List.Vector Bool m)
    (root : List.Vector Bool m) :
    ¬ treeValid D (pairTreeLeaf m) (2 * m + 1) (.complete root) := by
  intro hcomplete
  have hsurj := treeComplete_surjective D (pairTreeLeaf m) (2 * m + 1) (by
    intro a b
    obtain ⟨p, hp, ha, hb⟩ := pairTreeLeaf_enumerates m a b
    exact ⟨p, by omega, ha, hb⟩) root hcomplete
  have hcard : Fintype.card (List.Vector Bool m) = 2 ^ m := by
    rw [Fintype.card_congr (Equiv.vectorEquivFin Bool m)]
    simp
  have hbound := Fintype.card_le_of_surjective D hsurj
  have hineq : (2 ^ m : ℕ) * 2 ^ m ≤ 2 ^ m := by
    simpa only [Fintype.card_prod, hcard] using hbound
  cases m with
  | zero => omega
  | succ k =>
    have hpositive : 0 < (2 : ℕ) ^ k := by positivity
    simp only [pow_succ] at hineq
    nlinarith

/-- Exactly one first-failure record exists for the prescribed complete tree at positive rank. -/
theorem exists_unique_failureRecord {m : ℕ} (hm : 0 < m)
    (D : List.Vector Bool m → List.Vector Bool m × List.Vector Bool m) :
    ∃! r : FailureRecord (List.Vector Bool m), r.Valid D (pairTreeLeaf m) (2 * m + 1) := by
  have hv := treeRun_valid D (pairTreeLeaf m) (2 * m + 1)
  cases hout : treeRun D (pairTreeLeaf m) (2 * m + 1) with
  | complete root =>
    rw [hout] at hv
    exact False.elim (pairTree_not_complete hm D root hv)
  | failure f =>
    rw [hout] at hv
    refine ⟨f.toRecord, ⟨f, TreeFailure.parse_toRecord f, hv⟩, ?_⟩
    intro r hr
    exact FailureRecord.valid_unique D _ _ hr ⟨f, TreeFailure.parse_toRecord f, hv⟩

end RangeAvoidance
