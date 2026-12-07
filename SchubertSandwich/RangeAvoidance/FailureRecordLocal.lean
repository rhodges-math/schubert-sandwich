import SchubertSandwich.RangeAvoidance.FailureRecord
import SchubertSandwich.RangeAvoidance.TreeLocal

/-! # Local completion obligations of the stored failure record

Only the two child subtrees at failure and the completed left siblings at right
turns need checking. Every label in those subtrees is recomputed by descending
from its stored root. Their total number is linear in the tree height.
-/

namespace RangeAvoidance

/-- One subtree whose root is stored in a failure record. -/
structure StoredSubtree (α : Type*) where
  /-- Its address relative to the whole tree. -/
  address : List Bool
  /-- Its remaining height. -/
  height : ℕ
  /-- Its completed root label. -/
  root : α

/-- Regard a stored subtree as lying below the chosen first branch. -/
def StoredSubtree.prepend {α : Type*} (turn : Bool) (s : StoredSubtree α) : StoredSubtree α :=
  ⟨turn :: s.address, s.height, s.root⟩

/-- The completed left siblings and two completed children named by a failure spine. -/
def TreeFailure.completedSubtrees {α : Type*} : ℕ → TreeFailure α → List (StoredSubtree α)
  | 0, _ => []
  | h + 1, .here a b => [⟨[false], h, a⟩, ⟨[true], h, b⟩]
  | h + 1, .left f => (f.completedSubtrees h).map (StoredSubtree.prepend false)
  | h + 1, .right a f =>
    ⟨[false], h, a⟩ :: (f.completedSubtrees h).map (StoredSubtree.prepend true)

/-- At most height plus one completed roots are checked, even for malformed deep spines. -/
theorem TreeFailure.completedSubtrees_length_le {α : Type*} (h : ℕ) (f : TreeFailure α) :
    (f.completedSubtrees h).length ≤ h + 1 := by
  induction h generalizing f with
  | zero => simp [TreeFailure.completedSubtrees]
  | succ h ih =>
    cases f with
    | here a b => simp [TreeFailure.completedSubtrees]
    | left f => simpa only [TreeFailure.completedSubtrees, List.length_map] using
        (ih f).trans (by omega)
    | right a f =>
      simp only [TreeFailure.completedSubtrees, List.length_cons, List.length_map]
      have hf := ih f
      omega

/-- Every stored subtree has height at most that of the original complete tree. -/
theorem TreeFailure.completedSubtree_height_le {α : Type*} (h : ℕ) (f : TreeFailure α)
    (s : StoredSubtree α) (hs : s ∈ f.completedSubtrees h) : s.height ≤ h := by
  induction h generalizing f s with
  | zero => simp only [TreeFailure.completedSubtrees, List.not_mem_nil] at hs
  | succ h ih =>
    cases f with
    | here a b =>
      have hmem : s = ⟨[false], h, a⟩ ∨ s = ⟨[true], h, b⟩ := by
        simpa [TreeFailure.completedSubtrees] using hs
      rcases hmem with rfl | rfl <;> exact Nat.le_succ h
    | left f =>
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      exact (ih f t ht).trans (Nat.le_succ h)
    | right a f =>
      rcases List.mem_cons.mp hs with heq | hs
      · subst s
        exact Nat.le_succ h
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        exact (ih f t ht).trans (Nat.le_succ h)

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- A stored root completes precisely the prescribed leaves below its stored address. -/
def StoredSubtree.Complete (D : α → α × α) (leaf : List Bool → α)
    (s : StoredSubtree α) : Prop :=
  treeValid D (fun p => leaf (s.address ++ p)) s.height (.complete s.root)

/-- A valid first-failure spine has exactly an internal address, an omitted
child pair, and correctly completed stored subtrees. -/
theorem TreeFailure.valid_iff_local (D : α → α × α) (leaf : List Bool → α)
    (h : ℕ) (f : TreeFailure α) :
    treeValid D leaf h (.failure f) ↔
      f.toRecord.address.length < h ∧
      leastPreimage D (f.toRecord.leftRoot, f.toRecord.rightRoot) = none ∧
      ∀ s ∈ f.completedSubtrees h, s.Complete D leaf := by
  induction h generalizing leaf f with
  | zero => simp [treeValid]
  | succ h ih =>
    cases f with
    | here a b =>
      constructor
      · rintro ⟨hl, hr, hn⟩
        refine ⟨Nat.zero_lt_succ h, hn, ?_⟩
        intro s hs
        have hmem : s = ⟨[false], h, a⟩ ∨ s = ⟨[true], h, b⟩ := by
          simpa [TreeFailure.completedSubtrees] using hs
        rcases hmem with rfl | rfl
        · exact hl
        · exact hr
      · rintro ⟨_, hn, hs⟩
        exact ⟨hs ⟨[false], h, a⟩ (by simp [TreeFailure.completedSubtrees]),
          hs ⟨[true], h, b⟩ (by simp [TreeFailure.completedSubtrees]), hn⟩
    | left f =>
      constructor
      · intro hf
        obtain ⟨hd, hn, hs⟩ := (ih (fun p => leaf (false :: p)) f).mp hf
        refine ⟨Nat.succ_lt_succ hd, hn, ?_⟩
        intro s hmem
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
        exact hs t ht
      · rintro ⟨hd, hn, hs⟩
        apply (ih (fun p => leaf (false :: p)) f).mpr
        refine ⟨Nat.lt_of_succ_lt_succ hd, hn, ?_⟩
        intro s hmem
        exact hs (s.prepend false) (List.mem_map.mpr ⟨s, hmem, rfl⟩)
    | right a f =>
      constructor
      · rintro ⟨hl, hf⟩
        obtain ⟨hd, hn, hs⟩ := (ih (fun p => leaf (true :: p)) f).mp hf
        refine ⟨Nat.succ_lt_succ hd, hn, ?_⟩
        intro s hmem
        rcases List.mem_cons.mp hmem with heq | hmem
        · subst s
          exact hl
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
          exact hs t ht
      · rintro ⟨hd, hn, hs⟩
        refine ⟨hs ⟨[false], h, a⟩ (List.mem_cons_self), ?_⟩
        apply (ih (fun p => leaf (true :: p)) f).mpr
        refine ⟨Nat.lt_of_succ_lt_succ hd, hn, ?_⟩
        intro s hmem
        exact hs (s.prepend true) (List.mem_cons.mpr
          (Or.inr (List.mem_map.mpr ⟨s, hmem, rfl⟩)))

end RangeAvoidance
