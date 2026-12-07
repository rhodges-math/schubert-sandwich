import SchubertSandwich.Permanents.DoubledPathGrouping
import Mathlib.Algebra.BigOperators.ModEq

/-! # Multiplicity and low bits of grouped doubled paths

Each path contributes choose(2,j) to every segment when its common forward count is j.
A mixed path therefore makes its entire group divisible by the required power of two.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

variable {P O : Type*} [Fintype P] [Fintype O]

/-- The number of independent labelled segment choices in a fixed path-count profile. -/
def pathPatternMultiplicity (segments : ℕ) (counts : P → Fin 3) : ℕ :=
  ∏ pair, (Nat.choose 2 (counts pair).val) ^ segments

/-- Filtering grouped data by their counts and exterior bits leaves this exact product. -/
theorem card_doubledPathData_filter (segments : ℕ)
    (accepted : (P → Fin 3) → (O → Bool) → Prop) :
    Nat.card {data : DoubledPathData P O segments // accepted data.1 data.2.2} =
      ∑ counts : P → Fin 3,
        pathPatternMultiplicity segments counts * Nat.card {outside : O → Bool //
          accepted counts outside} := by
  let e : {data : DoubledPathData P O segments // accepted data.1 data.2.2} ≃
      Σ counts : P → Fin 3,
        (∀ pair, DoubledPathPattern segments (counts pair).val) ×
          {outside : O → Bool // accepted counts outside} :=
    { toFun := fun ⟨⟨counts, patterns, outside⟩, h⟩ => ⟨counts, patterns, ⟨outside, h⟩⟩
      invFun := fun ⟨counts, patterns, outside⟩ =>
        ⟨⟨counts, patterns, outside.val⟩, outside.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro counts _
  rw [Nat.card_prod]
  congr 1
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi, pathPatternMultiplicity]
  apply Finset.prod_congr rfl
  intro pair _
  simp only [card_forwardPair (counts pair).val (by have := (counts pair).isLt; omega),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A profile containing a mixed path has a full factor of two per segment. -/
theorem pathPatternMultiplicity_mixed_dvd (segments : ℕ) (counts : P → Fin 3)
    (hmixed : ∃ pair, counts pair = 1) :
    2 ^ segments ∣ pathPatternMultiplicity segments counts := by
  obtain ⟨pair, hpair⟩ := hmixed
  apply dvd_trans _ (Finset.dvd_prod_of_mem
    (fun pair => (Nat.choose 2 (counts pair).val) ^ segments) (Finset.mem_univ pair))
  simp only [hpair, Fin.val_one, Nat.choose_one_right]
  exact dvd_refl _

/-- Removing all mixed profiles preserves the accepted count modulo the segment power of two. -/
theorem card_doubledPathData_modEq_extreme (segments : ℕ)
    (accepted : (P → Fin 3) → (O → Bool) → Prop) :
    Nat.ModEq (2 ^ segments)
      (Nat.card {data : DoubledPathData P O segments // accepted data.1 data.2.2})
      (Nat.card {data : DoubledPathData P O segments //
        accepted data.1 data.2.2 ∧ ∀ pair, data.1 pair ≠ 1}) := by
  rw [card_doubledPathData_filter segments accepted,
    card_doubledPathData_filter segments
      (fun counts outside => accepted counts outside ∧ ∀ pair, counts pair ≠ 1)]
  apply Nat.ModEq.sum
  intro counts _
  by_cases hextreme : ∀ pair, counts pair ≠ 1
  · have hsets : {outside : O → Bool // accepted counts outside ∧ ∀ pair, counts pair ≠ 1} ≃
        {outside : O → Bool // accepted counts outside} :=
      Equiv.subtypeEquivRight (fun _ => and_iff_left hextreme)
    rw [Nat.card_congr hsets]
  · have hmixed : ∃ pair, counts pair = 1 := by simpa only [not_forall, not_not] using hextreme
    have hzero : Nat.card {outside : O → Bool //
        accepted counts outside ∧ ∀ pair, counts pair ≠ 1} = 0 := by
      have : IsEmpty {outside : O → Bool //
          accepted counts outside ∧ ∀ pair, counts pair ≠ 1} :=
        ⟨fun outside => hextreme outside.property.2⟩
      exact Nat.card_eq_zero.mpr (Or.inl this)
    rw [hzero, Nat.mul_zero]
    exact Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (pathPatternMultiplicity_mixed_dvd segments counts hmixed) _)

end Permanents
