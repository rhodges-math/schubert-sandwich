import SchubertSandwich.Permutations.Statistics.TranspositionCyclesPaths

/-! # Prefixes of minimal transposition factorizations

A transposition changes the cycle count by at most one. If a complete
factorization attains that lower bound, every prefix also attains it.
Consequently every forward step joins distinct cycles and the prefix
cycle partitions only become coarser.
-/

namespace SchubertIntersections

open Equiv Equiv.Perm

/-- The product of the first prescribed number of transpositions, clamped at the word length. -/
def transpositionPrefix {n m : ℕ} (edges : Fin m → Fin n × Fin n) (count : ℕ) :
    Perm (Fin n) :=
  (((List.ofFn edges).take count).map (fun e => swap e.1 e.2)).prod

/-- The empty transposition prefix is the identity permutation. -/
@[simp] private theorem transpositionPrefix_zero {n m : ℕ} (edges : Fin m → Fin n × Fin n) :
    transpositionPrefix edges 0 = 1 := rfl

/-- The complete prefix is the transposition product. -/
@[simp] theorem transpositionPrefix_final {n m : ℕ} (edges : Fin m → Fin n × Fin n) :
    transpositionPrefix edges m = transpositionProduct edges := by
  have htake : (List.ofFn edges).take m = List.ofFn edges := by
    simpa only [List.length_ofFn] using
      (List.take_length : (List.ofFn edges).take (List.ofFn edges).length = List.ofFn edges)
  simp only [transpositionPrefix, transpositionProduct, htake, List.map_ofFn, Function.comp_def]

/-- Adding the next edge right-multiplies the previous prefix by its transposition. -/
theorem transpositionPrefix_succ {n m : ℕ} (edges : Fin m → Fin n × Fin n) (j : Fin m) :
    transpositionPrefix edges (j.val + 1) =
      transpositionPrefix edges j.val * swap (edges j).1 (edges j).2 := by
  unfold transpositionPrefix
  rw [List.map_take, List.map_take]
  rw [List.prod_take_succ _ j.val (by simpa only [List.length_map, List.length_ofFn] using j.is_lt)]
  simp only [List.getElem_map, List.getElem_ofFn]

/-- Multiplying by a transposition word lowers any starting cycle count by at most its length. -/
theorem cycleCount_mul_list_lower {α : Type*} [Finite α] [DecidableEq α]
    (f : Perm α) (edges : List (α × α)) :
    permutationCycleCount f ≤
      permutationCycleCount (f * (edges.map (fun e => swap e.1 e.2)).prod) + edges.length := by
  induction edges generalizing f with
  | nil =>
      simpa only [List.map_nil, List.prod_nil, mul_one, List.length_nil, Nat.add_zero]
        using le_refl (permutationCycleCount f)
  | cons edge edges ih =>
      have hfirst := cycleCount_swap_lower f edge.1 edge.2
      have hrest := ih (f * swap edge.1 edge.2)
      simp only [List.map_cons, List.prod_cons, List.length_cons, mul_assoc] at hrest ⊢
      omega

/-- Every prefix of a minimal transposition factorization attains the same cycle-count bound. -/
theorem transpositionPrefix_cycleCount {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (hm : m ≤ n) (hcount : permutationCycleCount (transpositionProduct edges) = n - m)
    {j : ℕ} (hj : j ≤ m) : permutationCycleCount (transpositionPrefix edges j) = n - j := by
  let word := (List.ofFn edges).map (fun e => swap e.1 e.2)
  have hprefix : (word.take j).prod = transpositionPrefix edges j := by
    simp only [word, transpositionPrefix, List.map_take]
  have htotal : word.prod = transpositionProduct edges := by
    simp only [word, transpositionProduct, List.map_ofFn, Function.comp_def]
  have hfirst := cycleCount_mul_list_lower (1 : Perm (Fin n)) ((List.ofFn edges).take j)
  have hrest := cycleCount_mul_list_lower (transpositionPrefix edges j)
    ((List.ofFn edges).drop j)
  have hfull : transpositionPrefix edges j *
      (((List.ofFn edges).drop j).map (fun e => swap e.1 e.2)).prod =
        transpositionProduct edges := by
    rw [← hprefix]
    simpa only [word, List.map_drop, List.map_take] using
      (List.prod_take_mul_prod_drop word j).trans htotal
  rw [hfull, hcount] at hrest
  simp only [permutationCycleCount_one, Nat.card_fin, one_mul, List.length_take,
    List.length_drop, List.length_ofFn, min_eq_left hj] at hfirst hrest
  change n ≤ permutationCycleCount (transpositionPrefix edges j) + j at hfirst
  omega

/-- Every forward step in a minimal factorization joins two different prefix cycles. -/
theorem transpositionPrefix_joins {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (hne : ∀ i, (edges i).1 ≠ (edges i).2) (hm : m ≤ n)
    (hcount : permutationCycleCount (transpositionProduct edges) = n - m) (j : Fin m) :
    ¬SameCycle (transpositionPrefix edges j.val) (edges j).1 (edges j).2 := by
  intro hsame
  have hbefore := transpositionPrefix_cycleCount edges hm hcount j.is_lt.le
  have hafter := transpositionPrefix_cycleCount edges hm hcount (Nat.succ_le_of_lt j.is_lt)
  have hsplit := cycleCount_swap_split (transpositionPrefix edges j.val)
    (edges j).1 (edges j).2 (hne j) hsame
  rw [← transpositionPrefix_succ, hbefore, hafter] at hsplit
  omega

/-- The endpoints lie in one cycle after each joining step, so its reverse is a split. -/
theorem transpositionPrefix_sameCycle {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (hne : ∀ i, (edges i).1 ≠ (edges i).2) (hm : m ≤ n)
    (hcount : permutationCycleCount (transpositionProduct edges) = n - m) (j : Fin m) :
    SameCycle (transpositionPrefix edges (j.val + 1)) (edges j).1 (edges j).2 := by
  rw [transpositionPrefix_succ]
  exact sameCycle_swap_join _ _ _ (transpositionPrefix_joins edges hne hm hcount j)

/-- Cycle classes of a prefix remain inside the cycle classes of any later prefix. -/
theorem transpositionPrefix_refines {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (hne : ∀ i, (edges i).1 ≠ (edges i).2) (hm : m ≤ n)
    (hcount : permutationCycleCount (transpositionProduct edges) = n - m)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ m) {a b : Fin n}
    (hsame : SameCycle (transpositionPrefix edges j) a b) :
    SameCycle (transpositionPrefix edges k) a b := by
  induction k with
  | zero =>
      have hj : j = 0 := by omega
      simpa only [hj] using hsame
  | succ k ih =>
      by_cases hj : j = k + 1
      · simpa only [hj] using hsame
      · have hprev := ih (by omega) (by omega)
        have hkm : k < m := by omega
        rw [show k + 1 = (⟨k, hkm⟩ : Fin m).val + 1 from rfl, transpositionPrefix_succ]
        exact sameCycle_le_swap_join _ _ _
          (transpositionPrefix_joins edges hne hm hcount ⟨k, hkm⟩) hprev

end SchubertIntersections
