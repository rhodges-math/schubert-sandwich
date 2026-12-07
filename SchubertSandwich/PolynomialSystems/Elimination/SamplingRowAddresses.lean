import SchubertSandwich.PolynomialSystems.Elimination.FiniteLiftedSigns

/-! # Natural codes for active constraints and their diagonal moment rows -/

namespace PolynomialSystems

variable {m n : ℕ}

/-- Positive distinct row values, with the objective assigned one. -/
def samplingRowValue : Option (LiftedSignTest (Fin m)) → ℕ
  | none => 1
  | some (none, b) => 2 + b.toNat
  | some (some (j, i), b) => 4 + 2 * (j.val * m + i.val) + b.toNat

/-- Every row, including the objective, has a positive moment address. -/
theorem samplingRowValue_pos (i : Option (LiftedSignTest (Fin m))) : 0 < samplingRowValue i := by
  rcases i with _ | ⟨_ | ⟨_, _⟩, _⟩ <;> simp [samplingRowValue]

/-- The moment addresses are bounded by the size of the lifted sign family. -/
theorem samplingRowValue_le (i : Option (LiftedSignTest (Fin m))) : samplingRowValue i ≤ 6 * m + 3
  := by
  rcases i with _ | ⟨_ | ⟨j, i⟩, b⟩
  · simp [samplingRowValue]
  · cases b <;> simp [samplingRowValue]
  · have hj : j.val ≤ 2 := by have h := j.isLt; omega
    have h := Nat.mul_le_mul_right m hj
    have hi := i.isLt
    cases b <;> simp only [samplingRowValue, Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem fin3_mul_add_eq {j k : Fin 3} {i s : Fin m} (h : j.val * m + i.val = k.val * m +
  s.val) :
    j = k ∧ i = s := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hdiv (a : Fin 3) (b : Fin m) : (a.val * m + b.val) / m = a.val := by
    rw [Nat.mul_comm a.val, Nat.mul_add_div hm, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  have hmod (a : Fin 3) (b : Fin m) : (a.val * m + b.val) % m = b.val := by
    rw [Nat.mul_comm a.val, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  exact ⟨Fin.ext ((hdiv j i).symm.trans (h ▸ hdiv k s)),
    Fin.ext ((hmod j i).symm.trans (h ▸ hmod k s))⟩

/-- Distinct rows have distinct moment addresses. -/
theorem samplingRowValue_injective : Function.Injective (samplingRowValue (m := m)) := by
  rintro (_ | ⟨_ | ⟨j, i⟩, b⟩) (_ | ⟨_ | ⟨k, s⟩, c⟩) h
  all_goals (try cases b) <;> (try cases c) <;> simp only [samplingRowValue, Bool.toNat_false,
    Bool.toNat_true] at h
  all_goals try rfl
  all_goals try omega
  all_goals
    have hEq : j.val * m + i.val = k.val * m + s.val := by omega
    obtain ⟨rfl, rfl⟩ := fin3_mul_add_eq hEq
    rfl

/-- A length-n address tuple denotes the union of its present constraints. -/
def addressedActiveSet (rows : Fin n → Option (LiftedSignTest (Fin m))) : Finset (LiftedSignTest
  (Fin m)) :=
  Finset.univ.biUnion (fun j => (rows j).elim ∅ fun i => {i})

/-- A constraint is active exactly when it occurs in the row tuple. -/
theorem mem_addressedActiveSet_iff (rows : Fin n → Option (LiftedSignTest (Fin m)))
    (i : LiftedSignTest (Fin m)) : i ∈ addressedActiveSet rows ↔ ∃ j, rows j = some i := by
  simp only [addressedActiveSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
  apply exists_congr
  intro j
  cases rows j <;> simp [eq_comm]

/-- The set of active constraints has cardinality at most the row tuple length. -/
theorem addressedActiveSet_card_le (rows : Fin n → Option (LiftedSignTest (Fin m))) :
    (addressedActiveSet rows).card ≤ n := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _j : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro j _
      cases rows j <;> simp
    _ = n := by simp

/-- Every bounded active set has an address tuple. -/
theorem exists_addressedActiveSet (D : Finset (LiftedSignTest (Fin m))) (hD : D.card ≤ n) :
    ∃ rows : Fin n → Option (LiftedSignTest (Fin m)), addressedActiveSet rows = D := by
  let e : Fin D.card ≃ D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  let rows (j : Fin n) := if h : j.val < D.card then some (e ⟨j.val, h⟩).val else none
  refine ⟨rows, Finset.ext fun i => ?_⟩
  rw [mem_addressedActiveSet_iff]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j.val < D.card
    · change (if h : j.val < D.card then some (e ⟨j.val, h⟩).val else none) = some i at hj
      rw [dite_eq_left h, Option.some.injEq] at hj
      exact hj ▸ (e ⟨j.val, h⟩).property
    · rw [show rows j = none from dite_eq_right h] at hj
      contradiction
  · intro hi
    let j := e.symm ⟨i, hi⟩
    refine ⟨Fin.castLE hD j, ?_⟩
    simp only [rows, Fin.val_castLE, dite_eq_left j.isLt, j, e.apply_symm_apply]

end PolynomialSystems
