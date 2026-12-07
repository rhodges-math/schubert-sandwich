import SchubertSandwich.SchubertIntersections.MonkPaths

/-! # Values along transposition paths

Untouched positions keep their initial values. For a path with disjoint endpoint pairs,
a used position holds the initial value at its partner.
-/

namespace SchubertIntersections

/-- The two positions of a step, with false for the smaller endpoint of a sorted edge. -/
def transpositionEndpoint {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (slot : Fin m × Bool) : Fin n :=
  if slot.2 then (edges slot.1).2 else (edges slot.1).1

private theorem swap_fixes_of_untouched {n m : ℕ} {edges : Fin m → Fin n × Fin n}
    {i : Fin m} {p : Fin n} (h : ∀ b, p ≠ transpositionEndpoint edges (i, b)) :
    Equiv.swap (edges i).1 (edges i).2 p = p :=
  Equiv.swap_apply_of_ne_of_ne (h false) (h true)

/-- A position untouched by a prefix keeps its initial value. -/
theorem monkPathVertex_apply_untouched {n m : ℕ} (u : Equiv.Perm (Fin n))
    (edges : Fin m → Fin n × Fin n) (p : Fin n) (j : ℕ) (hj : j ≤ m)
    (h : ∀ i : Fin m, i.val < j → ∀ b, p ≠ transpositionEndpoint edges (i, b)) :
    monkPathVertex u edges j p = u p := by
  induction j with
  | zero => rw [monkPathVertex_zero]
  | succ j ih =>
      have hi : j < m := by omega
      rw [monkPathVertex_succ u edges ⟨j, hi⟩]
      change monkPathVertex u edges j (Equiv.swap (edges ⟨j, hi⟩).1 (edges ⟨j, hi⟩).2 p) = u p
      rw [swap_fixes_of_untouched (h ⟨j, hi⟩ (Nat.lt_succ_self _))]
      exact ih (by omega) (fun i hlt => h i (by omega))

/-- Once a position is touched along a path with disjoint endpoints, it holds the initial
value at the opposite endpoint of that step. -/
theorem monkPathVertex_apply_used {n m : ℕ} (u : Equiv.Perm (Fin n))
    (edges : Fin m → Fin n × Fin n) (hinj : Function.Injective (transpositionEndpoint edges))
    (i : Fin m) (b : Bool) (j : ℕ) (hi : i.val < j) (hj : j ≤ m) :
    monkPathVertex u edges j (transpositionEndpoint edges (i, b)) =
      u (transpositionEndpoint edges (i, !b)) := by
  induction j with
  | zero => omega
  | succ j ih =>
      have hjm : j < m := by omega
      let step : Fin m := ⟨j, hjm⟩
      rw [monkPathVertex_succ u edges step]
      change monkPathVertex u edges j
        (Equiv.swap (edges step).1 (edges step).2 (transpositionEndpoint edges (i, b))) = _
      by_cases hstep : j = i.val
      · have heq : step = i := Fin.ext hstep
        rw [heq]
        have hswap : Equiv.swap (edges i).1 (edges i).2 (transpositionEndpoint edges (i, b)) =
            transpositionEndpoint edges (i, !b) := by
          cases b
          · exact Equiv.swap_apply_left _ _
          · exact Equiv.swap_apply_right _ _
        rw [hswap]
        apply monkPathVertex_apply_untouched u edges _ j (by omega)
        intro l hlt c heq
        have he := congrArg (fun p : Fin m × Bool => p.1.val) (hinj heq)
        change i.val = l.val at he
        omega
      · rw [swap_fixes_of_untouched (edges := edges) (i := step) (fun c hc => ?_)]
        · exact ih (by omega) (by omega)
        · have he := congrArg (fun p : Fin m × Bool => p.1.val) (hinj hc)
          exact hstep he.symm

/-- A distinct endpoint of a star path retains its initial value before its own step. -/
theorem monkPathVertex_star_before {n m : ℕ} (u : Equiv.Perm (Fin n))
    (q : Fin m → Fin n) (h : Fin n) (hinj : Function.Injective q)
    (hqh : ∀ i, q i ≠ h) (i : Fin m) (k : ℕ) (hk : k ≤ i.val) :
    monkPathVertex u (fun j => (q j, h)) k (q i) = u (q i) := by
  apply monkPathVertex_apply_untouched u _ _ k (by have := i.isLt; omega)
  intro j hj b
  cases b
  · have hne : q i ≠ q j := by
      intro he
      have hv := congrArg Fin.val (hinj he)
      omega
    simpa [transpositionEndpoint] using hne
  · simpa [transpositionEndpoint] using hqh i

/-- After a star step the head holds the initial value at the step's distinct endpoint. -/
theorem monkPathVertex_star_head {n m : ℕ} (u : Equiv.Perm (Fin n))
    (q : Fin m → Fin n) (h : Fin n) (hinj : Function.Injective q)
    (hqh : ∀ i, q i ≠ h) (j : Fin m) :
    monkPathVertex u (fun i => (q i, h)) (j.val + 1) h = u (q j) := by
  rw [monkPathVertex_succ u (fun i => (q i, h)) j]
  change monkPathVertex u (fun i => (q i, h)) j.val (Equiv.swap (q j) h h) = u (q j)
  rw [Equiv.swap_apply_right]
  exact monkPathVertex_star_before u q h hinj hqh j j.val le_rfl

/-- Once used, a star endpoint retains the value held by the head immediately before its step. -/
theorem monkPathVertex_star_after {n m : ℕ} (u : Equiv.Perm (Fin n))
    (q : Fin m → Fin n) (h : Fin n) (hinj : Function.Injective q)
    (hqh : ∀ i, q i ≠ h) (i : Fin m) (k : ℕ) (hi : i.val < k) (hk : k ≤ m) :
    monkPathVertex u (fun j => (q j, h)) k (q i) =
      monkPathVertex u (fun j => (q j, h)) i.val h := by
  revert hi hk
  induction k with
  | zero => intro hi _; omega
  | succ k ih =>
    intro hi hk
    have hkm : k < m := by omega
    by_cases hki : k = i.val
    · subst k
      rw [monkPathVertex_succ u (fun j => (q j, h)) i]
      change monkPathVertex u (fun j => (q j, h)) i.val (Equiv.swap (q i) h (q i)) = _
      rw [Equiv.swap_apply_left]
    · rw [monkPathVertex_succ u (fun j => (q j, h)) ⟨k, hkm⟩]
      change monkPathVertex u (fun j => (q j, h)) k (Equiv.swap (q ⟨k, hkm⟩) h (q i)) = _
      have hqq : q i ≠ q ⟨k, hkm⟩ := by
        intro he
        exact hki (congrArg Fin.val (hinj he)).symm
      rw [Equiv.swap_apply_of_ne_of_ne hqq (hqh i)]
      exact ih (by omega) (by omega)

end SchubertIntersections
