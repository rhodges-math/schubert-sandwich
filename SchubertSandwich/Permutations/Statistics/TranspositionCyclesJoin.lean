import SchubertSandwich.Permutations.Statistics.TranspositionCycles

/-! # Joining two cycle classes

The new quotient is the old quotient with the second endpoint class removed; its
representatives are sent to the first endpoint class. This gives the exact drop by one.
-/

namespace SchubertIntersections

open Equiv Equiv.Perm

private noncomputable def cycleCollapse {α : Type*} (f : Perm α) (x y a : α) :
    Quotient (SameCycle.setoid f) := by
  classical
  exact if Quotient.mk (SameCycle.setoid f) a = Quotient.mk (SameCycle.setoid f) y then
    Quotient.mk (SameCycle.setoid f) x else Quotient.mk (SameCycle.setoid f) a

private theorem cycleCollapse_eq {α : Type*} (f : Perm α) (x y a b : α)
    (hab : SameCycle f a b) : cycleCollapse f x y a = cycleCollapse f x y b := by
  classical
  have hq : Quotient.mk (SameCycle.setoid f) a = Quotient.mk (SameCycle.setoid f) b :=
    Quotient.sound hab
  simp only [cycleCollapse, hq]

private theorem cycleCollapse_step {α : Type*} [DecidableEq α]
    (f : Perm α) (x y z : α) :
    cycleCollapse f x y ((f * swap x y) z) = cycleCollapse f x y z := by
  classical
  have hf (a : α) : cycleCollapse f x y (f a) = cycleCollapse f x y a :=
    cycleCollapse_eq f x y _ _ (sameCycle_apply_left.mpr SameCycle.rfl)
  rw [mul_apply, hf]
  by_cases hz : z = x
  · subst z
    simp [cycleCollapse]
  by_cases hy : z = y
  · subst z
    simp [cycleCollapse]
  rw [swap_apply_of_ne_of_ne hz hy]

private theorem cycleCollapse_orbit {α : Type*} [Finite α] [DecidableEq α]
    (f : Perm α) (x y : α) {a b : α} (hab : SameCycle (f * swap x y) a b) :
    cycleCollapse f x y a = cycleCollapse f x y b := by
  obtain ⟨k, rfl⟩ := hab.exists_nat_pow_eq
  have hpow : ∀ k : ℕ,
      cycleCollapse f x y (((f * swap x y) ^ k) a) = cycleCollapse f x y a := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', mul_apply, cycleCollapse_step, ih]
  exact (hpow k).symm

private theorem cycleCollapse_eq_iff {α : Type*} [Finite α] [DecidableEq α]
    (f : Perm α) (x y : α) (hxy : ¬ SameCycle f x y) (a b : α) :
    cycleCollapse f x y a = cycleCollapse f x y b ↔ SameCycle (f * swap x y) a b := by
  classical
  refine ⟨?_, cycleCollapse_orbit f x y⟩
  intro heq
  have hjoin := sameCycle_swap_join f x y hxy
  have hle {a b : α} (h : SameCycle f a b) : SameCycle (f * swap x y) a b :=
    sameCycle_le_swap_join f x y hxy h
  by_cases ha : Quotient.mk (SameCycle.setoid f) a = Quotient.mk (SameCycle.setoid f) y
  · have hay : SameCycle (f * swap x y) a y := hle (Quotient.exact ha)
    by_cases hb : Quotient.mk (SameCycle.setoid f) b = Quotient.mk (SameCycle.setoid f) y
    · exact hay.trans (hle (Quotient.exact hb)).symm
    · have hxb : SameCycle f x b := by
        apply Quotient.exact (s := SameCycle.setoid f)
        simpa only [cycleCollapse, ite_eq_left ha, ite_eq_right hb] using heq
      exact hay.trans (hjoin.symm.trans (hle hxb))
  · by_cases hb : Quotient.mk (SameCycle.setoid f) b = Quotient.mk (SameCycle.setoid f) y
    · have hax : SameCycle f a x := by
        apply Quotient.exact (s := SameCycle.setoid f)
        simpa only [cycleCollapse, ite_eq_right ha, ite_eq_left hb] using heq
      exact (hle hax).trans (hjoin.trans (hle (Quotient.exact hb)).symm)
    · apply hle
      apply Quotient.exact (s := SameCycle.setoid f)
      simpa only [cycleCollapse, ite_eq_right ha, ite_eq_right hb] using heq

/-- Joining distinct cycles identifies the new classes with all old classes except one. -/
noncomputable def cycleClassSwapJoin {α : Type*} [Finite α] [DecidableEq α]
    (f : Perm α) (x y : α) (hxy : ¬ SameCycle f x y) :
    Quotient (SameCycle.setoid (f * swap x y)) ≃
      {q : Quotient (SameCycle.setoid f) // q ≠ Quotient.mk (SameCycle.setoid f) y} := by
  classical
  have hne : Quotient.mk (SameCycle.setoid f) x ≠ Quotient.mk (SameCycle.setoid f) y :=
    fun h => hxy (Quotient.exact h)
  let mapClass (a : α) :
      {q : Quotient (SameCycle.setoid f) // q ≠ Quotient.mk (SameCycle.setoid f) y} :=
    ⟨cycleCollapse f x y a, by
      unfold cycleCollapse
      split_ifs with h
      · exact hne
      · exact h⟩
  let qmap : Quotient (SameCycle.setoid (f * swap x y)) →
      {q : Quotient (SameCycle.setoid f) // q ≠ Quotient.mk (SameCycle.setoid f) y} :=
    Quotient.lift mapClass (fun a b hab =>
      Subtype.ext (cycleCollapse_orbit f x y hab))
  refine Equiv.ofBijective qmap ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b heq
    apply Quotient.sound
    exact (cycleCollapse_eq_iff f x y hxy a b).mp (congrArg Subtype.val heq)
  · intro q
    obtain ⟨a, ha⟩ := Quotient.exists_rep q.val
    refine ⟨Quotient.mk _ a, Subtype.ext ?_⟩
    change cycleCollapse f x y a = q.val
    have hay : Quotient.mk (SameCycle.setoid f) a ≠ Quotient.mk (SameCycle.setoid f) y := by
      simpa only [ha] using q.prop
    rw [cycleCollapse, ite_eq_right hay, ha]

/-- A transposition between different cycles decreases their total number by exactly one. -/
theorem cycleCount_swap_join {α : Type*} [Finite α] [DecidableEq α]
    (f : Perm α) (x y : α) (hxy : ¬ SameCycle f x y) :
    permutationCycleCount (f * swap x y) + 1 = permutationCycleCount f := by
  classical
  let _ : Fintype (Quotient (SameCycle.setoid f)) := Fintype.ofFinite _
  let _ : Fintype
      {q : Quotient (SameCycle.setoid f) // q ≠ Quotient.mk (SameCycle.setoid f) y} :=
    Fintype.ofFinite _
  have hcard := Nat.card_congr (cycleClassSwapJoin f x y hxy)
  have hpos : 0 < Fintype.card (Quotient (SameCycle.setoid f)) :=
    Fintype.card_pos_iff.mpr ⟨Quotient.mk _ y⟩
  have hcompl : Nat.card
      {q : Quotient (SameCycle.setoid f) // q ≠ Quotient.mk (SameCycle.setoid f) y} + 1 =
      Nat.card (Quotient (SameCycle.setoid f)) := by
    calc
      _ = Fintype.card
          {q : Quotient (SameCycle.setoid f) // q ≠ Quotient.mk (SameCycle.setoid f) y} + 1 :=
        congrArg (fun k : ℕ => k + 1) Nat.card_eq_fintype_card
      _ = Fintype.card (Quotient (SameCycle.setoid f)) := by
        rw [Fintype.card_subtype_compl
          (fun q : Quotient (SameCycle.setoid f) => q = Quotient.mk (SameCycle.setoid f) y)]
        simp only [Fintype.card_subtype_eq]
        omega
      _ = _ := Nat.card_eq_fintype_card.symm
  exact (congrArg (fun k : ℕ => k + 1) hcard).trans hcompl

end SchubertIntersections
