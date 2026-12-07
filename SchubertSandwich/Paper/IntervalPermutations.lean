import SchubertSandwich.Paper.IntervalPositions
import SchubertSandwich.Paper.RestrictedSchubert
import SchubertSandwich.SchubertIntersections.MonkPaths
import SchubertSandwich.SchubertIntersections.TranspositionCyclesRelabel

/-! # The three permutations attached to interval rows -/

noncomputable section

namespace Sandwich.IntervalEndpoints

open Schubert.FinPermutation SchubertIntersections

/-- The initial zero-based value assigned to an endpoint or dummy event. -/
def eventValue {k : ℕ} : Event k → Fin (4 * k)
  | .inl (i, false) => ⟨2 * i.val, by have hi := i.isLt; omega⟩
  | .inl (i, true) => ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩
  | .inr (j, false) => ⟨2 * k + 2 * j.val, by have hj := j.isLt; omega⟩
  | .inr (j, true) => ⟨2 * k + 2 * j.val + 1, by have hj := j.isLt; omega⟩

private theorem eventValue_injective (k : ℕ) : Function.Injective (eventValue (k := k)) := by
  rintro (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) h <;> cases a <;> cases b
  all_goals
    have hi := i.isLt
    have hj := j.isLt
    have hval := congrArg Fin.val h
    simp only [eventValue] at hval
    first
    | have hij : i.val = j.val := by omega
      obtain rfl := Fin.ext hij
      rfl
    | omega

/-- Every initial value is assigned to exactly one event. -/
def eventValues (k : ℕ) : Event k ≃ Fin (4 * k) :=
  Equiv.ofBijective eventValue
    ((Fintype.bijective_iff_injective_and_card eventValue).mpr
      ⟨eventValue_injective k, by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        simp only [Fintype.card_fin]
        omega⟩)

private def exchangeEndpoints {k : ℕ} : Event k ≃ Event k where
  toFun
    | .inl (i, b) => .inl (i, !b)
    | .inr p => .inr p
  invFun
    | .inl (i, b) => .inl (i, !b)
    | .inr p => .inr p
  left_inv := by
    rintro (⟨i, b⟩ | p)
    · cases b <;> rfl
    · rfl
  right_inv := by
    rintro (⟨i, b⟩ | p)
    · cases b <;> rfl
    · rfl

/-- The initial permutation assigns consecutive values to each pair of row endpoints. -/
def initial {k : ℕ} (ends : IntervalEndpoints k) : Equiv.Perm (Fin (4 * k)) :=
  ends.eventNumbering.symm.trans (eventValues k)

/-- The target exchanges the endpoint values in every row. -/
def target {k : ℕ} (ends : IntervalEndpoints k) : Equiv.Perm (Fin (4 * k)) :=
  ends.eventNumbering.symm.trans (exchangeEndpoints.trans (eventValues k))

/-- The middle factor consists of the simple transpositions at the scanned cuts. -/
def simpleFactor {k : ℕ} (ends : IntervalEndpoints k) : Equiv.Perm (Fin (4 * k)) :=
  ((List.ofFn ends.cut).map (fun cut =>
    adjacentTransposition (adjacentPositionOfIndex cut))).prod

/-- The middle factor has the nonadjacent product form required by the restriction. -/
theorem simpleFactor_isNonadjacent {k : ℕ} (ends : IntervalEndpoints k) :
    IsNonadjacentSimpleProduct ends.simpleFactor := by
  refine ⟨List.ofFn ends.cut, List.pairwise_iff_getElem.mpr ?_, rfl⟩
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  exact ends.cut_separated hij

/-- The ordered cuts obey the separated-cuts hypothesis of the chain formula. -/
theorem cuts_separated {k : ℕ} (ends : IntervalEndpoints k) : SeparatedMonkCuts ends.cut :=
  fun _ _ hij => ends.cut_separated hij

/-- Both permutations read their assigned values at the numbered event positions. -/
theorem initial_at_event {k : ℕ} (ends : IntervalEndpoints k) (event : Event k) :
    ends.initial (ends.eventPosition event) = eventValue event := by
  change (eventValues k) (ends.eventNumbering.symm (ends.eventNumbering event)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The target reads the value of the opposite endpoint of a row and keeps the dummies. -/
theorem target_at_event {k : ℕ} (ends : IntervalEndpoints k) (event : Event k) :
    ends.target (ends.eventPosition event) = eventValue (exchangeEndpoints event) := by
  change (eventValues k) (exchangeEndpoints
    (ends.eventNumbering.symm (ends.eventNumbering event))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The target is obtained from the initial permutation by applying the endpoint exchange to
positions. -/
theorem initial_target_exchange {k : ℕ} (ends : IntervalEndpoints k) (event : Event k) :
    ends.target (ends.eventPosition event) =
      ends.initial (ends.eventPosition (exchangeEndpoints event)) := by
  rw [ends.target_at_event, ends.initial_at_event]

/-- The initial values at each row's endpoints are consecutive and increasing. -/
theorem initial_endpoints_adjacent {k : ℕ} (ends : IntervalEndpoints k) (row : Fin k) :
    (ends.initial (ends.eventPosition (closing row))).val =
      (ends.initial (ends.eventPosition (opening row))).val + 1 := by
  rw [ends.initial_at_event, ends.initial_at_event]
  rfl


/-- The opening or closing position of a row, with false for the opening. -/
def rowEndpoint {k : ℕ} (ends : IntervalEndpoints k) (slot : Fin k × Bool) : Fin (4 * k) :=
  ends.eventPosition (.inl slot)

/-- Every row endpoint has a distinct position. -/
theorem rowEndpoint_injective {k : ℕ} (ends : IntervalEndpoints k) :
    Function.Injective ends.rowEndpoint := by
  intro x y h
  exact Sum.inl.inj (ends.eventNumbering.injective h)

/-- The target carries the initial value at the other endpoint of the same row. -/
theorem target_rowEndpoint {k : ℕ} (ends : IntervalEndpoints k) (slot : Fin k × Bool) :
    ends.target (ends.rowEndpoint slot) = ends.initial (ends.rowEndpoint (slot.1, !slot.2)) := by
  obtain ⟨i, b⟩ := slot
  exact ends.initial_target_exchange (.inl (i, b))

/-- The target keeps the initial value at every dummy. -/
theorem target_dummy {k : ℕ} (ends : IntervalEndpoints k) (slot : Fin k × Bool) :
    ends.target (ends.eventPosition (.inr slot)) = ends.initial (ends.eventPosition (.inr slot)) :=
  ends.initial_target_exchange (.inr slot)

private theorem exchangeEndpoints_involutive {k : ℕ} (a : Event k) :
    exchangeEndpoints (exchangeEndpoints a) = a := by
  rcases a with ⟨i, b⟩ | p
  · cases b <;> rfl
  · rfl

private def endpointCycleLabel {k : ℕ} : Event k → Fin k ⊕ (Fin k × Bool)
  | .inl (i, _) => .inl i
  | .inr p => .inr p

private theorem endpointCycleLabel_eq {k : ℕ} (a b : Event k) :
    endpointCycleLabel a = endpointCycleLabel b ↔
      Equiv.Perm.SameCycle exchangeEndpoints a b := by
  rw [sameCycle_involution_iff exchangeEndpoints exchangeEndpoints_involutive]
  rcases a with ⟨i, a⟩ | ⟨i, a⟩ <;> rcases b with ⟨j, b⟩ | ⟨j, b⟩
  all_goals cases a <;> cases b <;> simp [endpointCycleLabel, exchangeEndpoints, eq_comm]

private def endpointCycleClasses (k : ℕ) :
    Quotient (Equiv.Perm.SameCycle.setoid (exchangeEndpoints (k := k))) ≃
      Fin k ⊕ (Fin k × Bool) := by
  let qmap : Quotient (Equiv.Perm.SameCycle.setoid (exchangeEndpoints (k := k))) →
      Fin k ⊕ (Fin k × Bool) :=
    Quotient.lift endpointCycleLabel (fun a b h => (endpointCycleLabel_eq a b).mpr h)
  refine Equiv.ofBijective qmap ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b hab
    exact Quotient.sound ((endpointCycleLabel_eq a b).mp hab)
  · rintro (i | p)
    · exact ⟨Quotient.mk _ (.inl (i, false)), rfl⟩
    · exact ⟨Quotient.mk _ (.inr p), rfl⟩

private theorem target_relative_eq {k : ℕ} (ends : IntervalEndpoints k) :
    ends.initial⁻¹ * ends.target = ends.eventNumbering.permCongr exchangeEndpoints := by
  ext p
  simp only [initial, target, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
    Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.permCongr_apply,
    Equiv.symm_apply_apply]

/-- The relative target has one two-cycle per row and one singleton per dummy event. -/
theorem target_relative_cycleCount {k : ℕ} (ends : IntervalEndpoints k) :
    permutationCycleCount (ends.initial⁻¹ * ends.target) = 3 * k := by
  rw [target_relative_eq, permutationCycleCount_relabel]
  have h := Nat.card_congr (endpointCycleClasses k)
  have hb : Nat.card Bool = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, hb] at h
  change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid exchangeEndpoints)) = 3 * k
  omega

/-- The only distinct points in one relative-target cycle are opposite endpoints of one row. -/
theorem target_relative_sameCycle {k : ℕ} (ends : IntervalEndpoints k)
    (p q : Fin (4 * k)) :
    Equiv.Perm.SameCycle (ends.initial⁻¹ * ends.target) p q ↔
      p = q ∨ ∃ row b, p = ends.rowEndpoint (row, b) ∧
        q = ends.rowEndpoint (row, !b) := by
  rw [target_relative_eq]
  obtain ⟨a, rfl⟩ := ends.eventNumbering.surjective p
  obtain ⟨b, rfl⟩ := ends.eventNumbering.surjective q
  rw [sameCycle_permCongr, sameCycle_involution_iff exchangeEndpoints
    exchangeEndpoints_involutive]
  constructor
  · rintro (hab | hab)
    · exact Or.inl (congrArg ends.eventNumbering hab.symm)
    · rcases a with ⟨row, bit⟩ | dummy
      · refine Or.inr ⟨row, bit, rfl, ?_⟩
        rw [hab]
        rfl
      · exact Or.inl (congrArg ends.eventNumbering hab.symm)
  · rintro (hab | ⟨row, bit, ha, hb⟩)
    · exact Or.inl (ends.eventNumbering.injective hab).symm
    · have ha' : a = .inl (row, bit) := ends.eventNumbering.injective ha
      have hb' : b = .inl (row, !bit) := ends.eventNumbering.injective hb
      subst a
      subst b
      exact Or.inr rfl

end Sandwich.IntervalEndpoints
