import SchubertSandwich.RangeAvoidance.TreeEvaluation

/-! # Polynomial-length refutations of completed subtrees

Applying the two-output map along an address recomputes every descendant from
one stored root. Completion fails precisely at a wrong leaf or at an internal
vertex admitting a smaller compatible parent.
-/

namespace RangeAvoidance

variable {α : Type*}

/-- Recompute a descendant label by applying the two-output map along its path. -/
def treeDescend (D : α → α × α) : α → List Bool → α
  | root, [] => root
  | root, false :: p => treeDescend D (D root).1 p
  | root, true :: p => treeDescend D (D root).2 p

/-- Descending along a concatenation first reaches the intermediate subtree root. -/
theorem treeDescend_append (D : α → α × α) (root : α) (p q : List Bool) :
    treeDescend D root (p ++ q) = treeDescend D (treeDescend D root p) q := by
  induction p generalizing root with
  | nil => rfl
  | cons b p ih => cases b <;> exact ih _

variable [Fintype α] [LinearOrder α]

/-- Completion is exactly correct leaves and the absence of a smaller parent
at every internal address; no full subtree is stored in this characterization. -/
theorem treeComplete_iff_local (D : α → α × α) (leaf : List Bool → α)
    (h : ℕ) (root : α) :
    treeValid D leaf h (.complete root) ↔
      (∀ p, p.length = h → treeDescend D root p = leaf p) ∧
      (∀ p, p.length < h → ∀ a, a < treeDescend D root p →
        D a ≠ D (treeDescend D root p)) := by
  induction h generalizing leaf root with
  | zero =>
    constructor
    · intro hroot
      refine ⟨?_, ?_⟩
      · intro p hp
        have hp' : p = [] := List.eq_nil_of_length_eq_zero hp
        subst p
        exact hroot
      · intro p hp
        omega
    · rintro ⟨hleaf, _⟩
      exact hleaf [] rfl
  | succ h ih =>
    constructor
    · rintro ⟨hl, hr, hparent⟩
      have hl' := (ih (fun p => leaf (false :: p)) (D root).1).mp hl
      have hr' := (ih (fun p => leaf (true :: p)) (D root).2).mp hr
      have hp := (leastPreimage_eq_some_iff D (D root) root).mp hparent
      refine ⟨?_, ?_⟩
      · intro p hpLen
        cases p with
        | nil => simp at hpLen
        | cons b p =>
          have hlen : p.length = h := by simpa using hpLen
          cases b with
          | false => exact hl'.1 p hlen
          | true => exact hr'.1 p hlen
      · intro p hpLen a ha
        cases p with
        | nil => exact hp.2 a ha
        | cons b p =>
          have hlen : p.length < h := by simpa using hpLen
          cases b with
          | false => exact hl'.2 p hlen a ha
          | true => exact hr'.2 p hlen a ha
    · rintro ⟨hleaf, hparent⟩
      refine ⟨(ih _ _).mpr ⟨?_, ?_⟩, (ih _ _).mpr ⟨?_, ?_⟩, ?_⟩
      · intro p hp
        exact hleaf (false :: p) (by simpa using hp)
      · intro p hp a ha
        exact hparent (false :: p) (by simpa using hp) a ha
      · intro p hp
        exact hleaf (true :: p) (by simpa using hp)
      · intro p hp a ha
        exact hparent (true :: p) (by simpa using hp) a ha
      · apply (leastPreimage_eq_some_iff D (D root) root).mpr
        exact ⟨rfl, hparent [] (by simp)⟩

/-- A local challenge is an address, with an alternative parent only when needed. -/
inductive TreeChallenge (α : Type*) where
  /-- Challenge the prescribed label at a leaf address. -/
  | leaf (path : List Bool)
  /-- Challenge leastness at an internal address by giving a smaller label. -/
  | parent (path : List Bool) (alternative : α)

/-- The address in either kind of local completed-subtree challenge. -/
def TreeChallenge.path {α : Type*} : TreeChallenge α → List Bool
  | .leaf p => p
  | .parent p _ => p

/-- A challenge refutes completion by a wrong leaf or a smaller compatible parent. -/
def treeRefutes (D : α → α × α) (leaf : List Bool → α) (h : ℕ) (root : α) :
    TreeChallenge α → Prop
  | .leaf p => p.length = h ∧ treeDescend D root p ≠ leaf p
  | .parent p a => p.length < h ∧ a < treeDescend D root p ∧
    D a = D (treeDescend D root p)

omit [Fintype α] in
/-- Every accepted local challenge uses an address no longer than the subtree height. -/
theorem treeRefutes_path_le (D : α → α × α) (leaf : List Bool → α) (h : ℕ)
    (root : α) (c : TreeChallenge α) (hc : treeRefutes D leaf h root c) :
    c.path.length ≤ h := by
  cases c with
  | leaf p => exact hc.1.le
  | parent p a => exact hc.1.le

/-- The local checker has no accepted challenge exactly when the subtree is complete. -/
theorem treeComplete_iff_no_refutation (D : α → α × α) (leaf : List Bool → α)
    (h : ℕ) (root : α) :
    treeValid D leaf h (.complete root) ↔ ∀ c, ¬ treeRefutes D leaf h root c := by
  rw [treeComplete_iff_local]
  constructor
  · rintro ⟨hleaf, hparent⟩ c
    cases c with
    | leaf p => exact fun hc => hc.2 (hleaf p hc.1)
    | parent p a => exact fun hc => hparent p hc.1 a hc.2.1 hc.2.2
  · intro hnone
    refine ⟨?_, ?_⟩
    · intro p hp
      by_contra hwrong
      exact hnone (.leaf p) ⟨hp, hwrong⟩
    · intro p hp a ha hpair
      exact hnone (.parent p a) ⟨hp, ha, hpair⟩

/-- Every invalid completed-subtree claim has one polynomial-length local refutation. -/
theorem exists_treeRefutation_iff (D : α → α × α) (leaf : List Bool → α)
    (h : ℕ) (root : α) :
    (∃ c, treeRefutes D leaf h root c) ↔ ¬ treeValid D leaf h (.complete root) := by
  constructor
  · rintro ⟨c, hc⟩ hcomplete
    exact (treeComplete_iff_no_refutation D leaf h root).mp hcomplete c hc
  · intro hnot
    classical
    by_contra hnone
    apply hnot
    apply (treeComplete_iff_no_refutation D leaf h root).mpr
    intro c hc
    exact hnone ⟨c, hc⟩

end RangeAvoidance
