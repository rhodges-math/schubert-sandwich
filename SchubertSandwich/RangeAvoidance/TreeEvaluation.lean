import SchubertSandwich.RangeAvoidance.TreeLeast

/-! # The first failure in a postorder least-preimage tree

Left subtrees are completed before right subtrees, and both children are
completed before their parent is searched. A failure spine stores no data at a
left turn and stores the completed left root at a right turn.
-/

namespace RangeAvoidance

/-- The path to a failed vertex, its two child roots, and left roots at right turns. -/
inductive TreeFailure (α : Type*) where
  /-- Both child subtrees completed, but their ordered roots have no preimage. -/
  | here (leftRoot rightRoot : α)
  /-- The first failure occurred in the left subtree. -/
  | left (below : TreeFailure α)
  /-- The left subtree completed and the first failure occurred in the right subtree. -/
  | right (leftRoot : α) (below : TreeFailure α)
  deriving DecidableEq

/-- A postorder computation either completes with a root or stops at its first failure. -/
inductive TreeOutcome (α : Type*) where
  /-- Every vertex received its prescribed leaf label or least-preimage parent label. -/
  | complete (root : α)
  /-- The first failed internal vertex is recorded by its failure spine. -/
  | failure (record : TreeFailure α)
  deriving DecidableEq

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Complete-tree evaluation in exact left-right-parent postorder. -/
def treeRun (D : α → α × α) : (List Bool → α) → ℕ → TreeOutcome α
  | leaf, 0 => .complete (leaf [])
  | leaf, h + 1 =>
    match treeRun D (fun p => leaf (false :: p)) h with
    | .failure f => .failure (.left f)
    | .complete a =>
      match treeRun D (fun p => leaf (true :: p)) h with
      | .failure f => .failure (.right a f)
      | .complete b =>
        match leastPreimage D (a, b) with
        | none => .failure (.here a b)
        | some root => .complete root

/-- The local postorder obligations of a proposed completed root or failure spine. -/
def treeValid (D : α → α × α) : (List Bool → α) → ℕ → TreeOutcome α → Prop
  | leaf, 0, .complete a => a = leaf []
  | _, 0, .failure _ => False
  | leaf, h + 1, .complete a =>
    treeValid D (fun p => leaf (false :: p)) h (.complete (D a).1) ∧
    treeValid D (fun p => leaf (true :: p)) h (.complete (D a).2) ∧
    leastPreimage D (D a) = some a
  | leaf, h + 1, .failure (.here a b) =>
    treeValid D (fun p => leaf (false :: p)) h (.complete a) ∧
    treeValid D (fun p => leaf (true :: p)) h (.complete b) ∧
    leastPreimage D (a, b) = none
  | leaf, h + 1, .failure (.left f) =>
    treeValid D (fun p => leaf (false :: p)) h (.failure f)
  | leaf, h + 1, .failure (.right a f) =>
    treeValid D (fun p => leaf (false :: p)) h (.complete a) ∧
    treeValid D (fun p => leaf (true :: p)) h (.failure f)

/-- The postorder computation satisfies all of its completion or first-failure obligations. -/
theorem treeRun_valid (D : α → α × α) (leaf : List Bool → α) (h : ℕ) :
    treeValid D leaf h (treeRun D leaf h) := by
  induction h generalizing leaf with
  | zero => rfl
  | succ h ih =>
    rw [treeRun]
    cases hL : treeRun D (fun p => leaf (false :: p)) h with
    | failure f =>
      have hl := ih (fun p => leaf (false :: p))
      rw [hL] at hl
      exact hl
    | complete a =>
      dsimp only
      have hl := ih (fun p => leaf (false :: p))
      rw [hL] at hl
      cases hR : treeRun D (fun p => leaf (true :: p)) h with
      | failure f =>
        have hr := ih (fun p => leaf (true :: p))
        rw [hR] at hr
        exact ⟨hl, hr⟩
      | complete b =>
        dsimp only
        have hr := ih (fun p => leaf (true :: p))
        rw [hR] at hr
        cases hP : leastPreimage D (a, b) with
        | none => exact ⟨hl, hr, hP⟩
        | some root =>
          have hroot := (leastPreimage_eq_some_iff D (a, b) root).mp hP
          change treeValid D (fun p => leaf (false :: p)) h (.complete (D root).1) ∧
            treeValid D (fun p => leaf (true :: p)) h (.complete (D root).2) ∧
              leastPreimage D (D root) = some root
          rw [hroot.1]
          exact ⟨hl, hr, hP⟩

/-- Every valid proposed outcome is exactly the deterministic postorder outcome. -/
theorem treeRun_eq_of_valid (D : α → α × α) (leaf : List Bool → α) (h : ℕ)
    (outcome : TreeOutcome α) (hvalid : treeValid D leaf h outcome) :
    treeRun D leaf h = outcome := by
  induction h generalizing leaf outcome with
  | zero =>
    cases outcome with
    | complete a => exact congrArg TreeOutcome.complete hvalid.symm
    | failure f => exact False.elim hvalid
  | succ h ih =>
    cases outcome with
    | complete a =>
      obtain ⟨hl, hr, ha⟩ := hvalid
      rw [treeRun, ih _ _ hl]
      dsimp only
      rw [ih _ _ hr]
      dsimp only
      rw [ha]
    | failure f =>
      cases f with
      | here a b =>
        obtain ⟨hl, hr, hn⟩ := hvalid
        rw [treeRun, ih _ _ hl]
        dsimp only
        rw [ih _ _ hr]
        dsimp only
        rw [hn]
      | left f =>
        rw [treeRun, ih _ _ hvalid]
      | right a f =>
        obtain ⟨hl, hr⟩ := hvalid
        rw [treeRun, ih _ _ hl, ih _ _ hr]

/-- There is exactly one postorder outcome, including empty completed subtrees. -/
theorem exists_unique_treeOutcome (D : α → α × α) (leaf : List Bool → α) (h : ℕ) :
    ∃! outcome, treeValid D leaf h outcome := by
  refine ⟨treeRun D leaf h, treeRun_valid D leaf h, ?_⟩
  intro outcome hvalid
  exact (treeRun_eq_of_valid D leaf h outcome hvalid).symm

end RangeAvoidance
