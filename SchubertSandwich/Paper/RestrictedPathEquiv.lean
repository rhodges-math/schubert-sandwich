import SchubertSandwich.Paper.RestrictedPathPadding

/-! # Unique padding of crossing chains -/

noncomputable section

namespace Sandwich

open SchubertIntersections

private def padMonkEdges {n : ℕ} (hn : 0 < n) (cuts : List (Fin (n - 1)))
    (edges : Fin cuts.length → Fin n × Fin n) (cut : Fin (n - 1)) : Fin n × Fin n :=
  if hm : cut ∈ cuts then edges (Classical.choose (List.mem_iff_get.mp hm))
  else (⟨0, hn⟩, ⟨0, hn⟩)

private theorem padMonkEdges_inactive {n : ℕ} (hn : 0 < n) (cuts : List (Fin (n - 1)))
    (edges : Fin cuts.length → Fin n × Fin n) (cut : Fin (n - 1)) (hm : cut ∉ cuts) :
    padMonkEdges hn cuts edges cut = (⟨0, hn⟩, ⟨0, hn⟩) := by
  rw [padMonkEdges, dite_eq_right hm]

private theorem padMonkEdges_active {n : ℕ} (hn : 0 < n) (cuts : List (Fin (n - 1)))
    (hsorted : cuts.SortedLT) (edges : Fin cuts.length → Fin n × Fin n) (i : Fin cuts.length) :
    padMonkEdges hn cuts edges (cuts.get i) = edges i := by
  have hm : cuts.get i ∈ cuts := List.get_mem cuts i
  rw [padMonkEdges, dite_eq_left hm]
  apply congrArg edges
  exact hsorted.injective (Classical.choose_spec (List.mem_iff_get.mp hm))

private theorem compact_of_pad {n : ℕ} (hn : 0 < n) (cuts : List (Fin (n - 1)))
    (hsorted : cuts.SortedLT) (edges : Fin cuts.length → Fin n × Fin n) :
    compactMonkEdges cuts (padMonkEdges hn cuts edges) = edges :=
  funext (padMonkEdges_active hn cuts hsorted edges)

private theorem compact_of_paddedChain {n : ℕ} {cuts : List (Fin (n - 1))}
    (hsorted : cuts.SortedLT) {u w : Equiv.Perm (Fin n)} {slots : Fin (n - 1) → Fin n × Fin n}
    (h : PaddedMonkChain cuts u w slots) :
    MonkChain cuts.get u w (compactMonkEdges cuts slots) := by
  refine ⟨(monkPathVertex_at_end hsorted u slots h.2.2).symm.trans h.1, ?_⟩
  intro i
  rw [← monkPathVertex_at_active hsorted u slots h.2.2 i]
  exact h.2.1 (cuts.get i) (List.get_mem cuts i)

private theorem padded_of_compactChain {n : ℕ} (hn : 0 < n) {cuts : List (Fin (n - 1))}
    (hsorted : cuts.SortedLT) {u w : Equiv.Perm (Fin n)} {edges : Fin cuts.length → Fin n × Fin n}
    (h : MonkChain cuts.get u w edges) :
    PaddedMonkChain cuts u w (padMonkEdges hn cuts edges) := by
  let slots := padMonkEdges hn cuts edges
  have hzero (cut : Fin (n - 1)) (hm : cut ∉ cuts) :
      (slots cut).1.val = 0 ∧ (slots cut).2.val = 0 := by
    change (padMonkEdges hn cuts edges cut).1.val = 0 ∧
      (padMonkEdges hn cuts edges cut).2.val = 0
    rw [padMonkEdges_inactive hn cuts edges cut hm]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, hzero⟩
  · rw [monkPathVertex_at_end hsorted u slots hzero, compact_of_pad hn cuts hsorted edges]
    exact h.1
  · intro cut hm
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
    rw [monkPathVertex_at_active hsorted u slots hzero, compact_of_pad hn cuts hsorted edges]
    rw [padMonkEdges_active hn cuts hsorted]
    exact h.2 i

/-- Each saturated crossing chain has exactly one fixed-slot witness. -/
def paddedMonkChainEquiv {n : ℕ} (hn : 0 < n) (cuts : List (Fin (n - 1)))
    (hsorted : cuts.SortedLT) (u w : Equiv.Perm (Fin n)) :
    {slots : Fin (n - 1) → Fin n × Fin n // PaddedMonkChain cuts u w slots} ≃
      {edges : Fin cuts.length → Fin n × Fin n // MonkChain cuts.get u w edges} where
  toFun slots := ⟨compactMonkEdges cuts slots.val, compact_of_paddedChain hsorted slots.property⟩
  invFun chain := ⟨padMonkEdges hn cuts chain.val, padded_of_compactChain hn hsorted chain.property⟩
  left_inv slots := by
    apply Subtype.ext
    funext j
    change padMonkEdges hn cuts (compactMonkEdges cuts slots.val) j = slots.val j
    by_cases h : j ∈ cuts
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
      exact padMonkEdges_active hn cuts hsorted _ i
    · rw [padMonkEdges_inactive hn cuts _ j h]
      apply Prod.ext <;> apply Fin.ext
      · exact (slots.property.2.2 j h).1.symm
      · exact (slots.property.2.2 j h).2.symm
  right_inv chain := Subtype.ext (compact_of_pad hn cuts hsorted chain.val)

end Sandwich
