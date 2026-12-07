import SchubertSandwich.Paper.DescentProduct

/-! # Correctness of the local descent product test -/

namespace Sandwich

/-- A bounded vector swaps neighboring positions or fixes them. -/
def neighborEntriesCheck (z : List Bool) : Prop :=
  let v := secondPermutationEntry z
  ∀ i < inputDimension z, v i ≤ i + 1 ∧ i ≤ v i + 1 ∧ v (v i) = i

attribute [local irreducible] inputDimension secondPermutationEntry

private theorem forward_of_active {z : List Bool} (h : neighborEntriesCheck z) {i : ℕ}
    (hi : activeDescentCut z i) : secondPermutationEntry z i = i + 1 := by
  obtain ⟨hbound, hdescending⟩ := hi
  unfold pathCutDescent at hdescending
  have ha := (h i (by omega)).1
  have hb := (h (i + 1) (by omega)).2.1
  omega

private theorem active_of_forward {z : List Bool} (h : neighborEntriesCheck z) {i : ℕ}
    (hi : i + 1 < inputDimension z) (hv : secondPermutationEntry z i = i + 1) :
    activeDescentCut z i := by
  have hback := (h i (by omega)).2.2
  rw [hv] at hback
  refine ⟨by omega, ?_⟩
  unfold pathCutDescent
  rw [hv, hback]
  omega

private theorem backward_of_preceding {z : List Bool} (h : neighborEntriesCheck z) {i : ℕ}
    (hi : precedingDescentCut z i) : secondPermutationEntry z i = i - 1 := by
  obtain ⟨hpos, hactive⟩ := hi
  have hb := hactive.1
  have hv := forward_of_active h hactive
  have hback := (h (i - 1) (by omega)).2.2
  rwa [hv, Nat.sub_add_cancel hpos] at hback

private theorem preceding_of_backward {z : List Bool} (h : neighborEntriesCheck z) {i : ℕ}
    (hi : i < inputDimension z) (hpos : 0 < i) (hv : secondPermutationEntry z i = i - 1) :
    precedingDescentCut z i := by
  refine ⟨hpos, ?_⟩
  have hback := (h i hi).2.2
  rw [hv] at hback
  exact active_of_forward h (by omega) (by rwa [Nat.sub_add_cancel hpos])

/-- The exact descent test and local two-cycle condition recognize the same bounded vectors. -/
theorem descentProductCheck_iff_neighborEntries {z : List Bool}
    (hbounded : ∀ i < inputDimension z, secondPermutationEntry z i < inputDimension z) :
    descentProductCheck z ↔ neighborEntriesCheck z := by
  constructor
  · intro h i hi
    have hentry := h.2 i hi
    by_cases hright : activeDescentCut z i
    · have hbound := hright.1
      have hn : i + 1 < inputDimension z := by omega
      have hnext := h.1 i hbound hright
      have hprev : precedingDescentCut z (i + 1) := ⟨Nat.zero_lt_succ _, by
        rwa [Nat.add_sub_cancel]⟩
      have hback := h.2 (i + 1) hn
      rw [descentProductEntry, ite_eq_left hright] at hentry
      rw [descentProductEntry, ite_eq_right hnext, ite_eq_left hprev, Nat.add_sub_cancel] at hback
      rw [hentry, hback]
      omega
    · by_cases hprev : precedingDescentCut z i
      · have hpos := hprev.1
        have hother := h.2 (i - 1) (by omega)
        rw [descentProductEntry, ite_eq_left hprev.2, Nat.sub_add_cancel hpos] at hother
        rw [descentProductEntry, ite_eq_right hright, ite_eq_left hprev] at hentry
        rw [hentry, hother]
        omega
      · rw [descentProductEntry, ite_eq_right hright, ite_eq_right hprev] at hentry
        rw [hentry, hentry]
        exact ⟨Nat.le_succ _, Nat.le_succ _, rfl⟩
  · intro h
    constructor
    · intro i hi hfirst hnext
      have hf := forward_of_active h hfirst
      have hs := forward_of_active h hnext
      have hv := (h i (by omega)).2.2
      rw [hf, hs] at hv
      omega
    · intro i hi
      by_cases hright : activeDescentCut z i
      · rw [descentProductEntry, ite_eq_left hright]
        exact forward_of_active h hright
      · rw [descentProductEntry, ite_eq_right hright]
        by_cases hprev : precedingDescentCut z i
        · rw [ite_eq_left hprev]
          exact backward_of_preceding h hprev
        · rw [ite_eq_right hprev]
          obtain ⟨hmax, hmin, _⟩ := h i hi
          refine le_antisymm ?_ ?_
          · by_contra hh
            have heq : secondPermutationEntry z i = i + 1 := by omega
            have hsize := hbounded i hi
            exact hright (active_of_forward h (by omega) heq)
          · by_contra hh
            have heq : secondPermutationEntry z i = i - 1 := by omega
            exact hprev (preceding_of_backward h hi (by omega) heq)

end Sandwich
