import SchubertSandwich.Permutations.Statistics.TranspositionCyclesSplit

/-! # Minimal transposition paths

Each step lowers the cycle count by at most one. Attaining the lower bound forces every
step to join two cycles; the old classes then remain inside the final cycle classes.
-/

namespace SchubertIntersections

open Equiv Equiv.Perm

/-- The identity has one cycle for every point, including on an empty carrier. -/
@[simp] theorem permutationCycleCount_one {α : Type*} :
    permutationCycleCount (1 : Perm α) = Nat.card α := by
  let e : α ≃ Quotient (SameCycle.setoid (1 : Perm α)) := Equiv.ofBijective
    (Quotient.mk (SameCycle.setoid (1 : Perm α)))
    ⟨fun _ _ h => sameCycle_one.mp (Quotient.exact h), Quotient.mk_surjective⟩
  exact (Nat.card_congr e).symm

/-- One swap can decrease the number of cycle classes by at most one. -/
theorem cycleCount_swap_lower {α : Type*} [Finite α] [DecidableEq α]
    (f : Perm α) (x y : α) :
    permutationCycleCount f ≤ permutationCycleCount (f * swap x y) + 1 := by
  classical
  by_cases hne : x = y
  · subst y
    rw [swap_self]
    change permutationCycleCount f ≤ permutationCycleCount (f * 1) + 1
    rw [mul_one]
    omega
  by_cases hxy : SameCycle f x y
  · rw [cycleCount_swap_split f x y hne hxy]
    omega
  · exact (cycleCount_swap_join f x y hxy).ge

private theorem cycleCount_list_lower {α : Type*} [Finite α] [DecidableEq α]
    (L : List (α × α)) :
    Nat.card α ≤ permutationCycleCount (L.map (fun e => swap e.1 e.2)).prod + L.length := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L e ih =>
    have hs := cycleCount_swap_lower (L.map (fun e => swap e.1 e.2)).prod e.1 e.2
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, List.length_append, List.length_singleton]
    omega

private theorem sameCycle_list_minimal {α : Type*} [Finite α] [DecidableEq α]
    (L : List (α × α)) (hne : ∀ e ∈ L, e.1 ≠ e.2)
    (hlen : L.length ≤ Nat.card α)
    (hcount : permutationCycleCount (L.map (fun e => swap e.1 e.2)).prod =
      Nat.card α - L.length) :
    ∀ e ∈ L, SameCycle (L.map (fun e => swap e.1 e.2)).prod e.1 e.2 := by
  classical
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L e ih =>
    have hlen' : L.length + 1 ≤ Nat.card α := by simpa using hlen
    have hcount' :
        permutationCycleCount ((L.map (fun e => swap e.1 e.2)).prod * swap e.1 e.2) =
          Nat.card α - (L.length + 1) := by simpa using hcount
    have hlower := cycleCount_list_lower L
    have hstep := cycleCount_swap_lower (L.map (fun e => swap e.1 e.2)).prod e.1 e.2
    have hpast : permutationCycleCount (L.map (fun e => swap e.1 e.2)).prod =
        Nat.card α - L.length := by omega
    have hdistinct : e.1 ≠ e.2 := hne e (by simp)
    have hjoin : ¬ SameCycle (L.map (fun e => swap e.1 e.2)).prod e.1 e.2 := by
      intro hs
      have := cycleCount_swap_split (L.map (fun e => swap e.1 e.2)).prod
        e.1 e.2 hdistinct hs
      omega
    have hold := ih (fun a ha => hne a (by simp [ha])) (by omega) hpast
    intro a ha
    have hmem : a ∈ L ∨ a = e := by simpa using ha
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one]
    rcases hmem with ha | heq
    · exact sameCycle_le_swap_join _ e.1 e.2 hjoin (hold a ha)
    · subst a
      exact sameCycle_swap_join _ e.1 e.2 hjoin

/-- Reaching the minimal cycle count puts both ends of every swap in a final cycle. -/
theorem sameCycle_of_minimal_cycleCount {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (hne : ∀ i, (edges i).1 ≠ (edges i).2) (hm : m ≤ n)
    (hcount : permutationCycleCount (transpositionProduct edges) = n - m) :
    ∀ i, SameCycle (transpositionProduct edges) (edges i).1 (edges i).2 := by
  have hlist : ∀ e ∈ List.ofFn edges, e.1 ≠ e.2 := by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact hne i
  have hlen : (List.ofFn edges).length ≤ Nat.card (Fin n) := by simpa using hm
  have hc : permutationCycleCount
      ((List.ofFn edges).map (fun e => swap e.1 e.2)).prod =
      Nat.card (Fin n) - (List.ofFn edges).length := by
    simpa only [List.map_ofFn, Function.comp_def, List.length_ofFn, Nat.card_fin,
      transpositionProduct] using hcount
  intro i
  have h := sameCycle_list_minimal (List.ofFn edges) hlist hlen hc (edges i)
    (List.mem_ofFn.mpr ⟨i, rfl⟩)
  simpa only [List.map_ofFn, Function.comp_def, transpositionProduct] using h

end SchubertIntersections
