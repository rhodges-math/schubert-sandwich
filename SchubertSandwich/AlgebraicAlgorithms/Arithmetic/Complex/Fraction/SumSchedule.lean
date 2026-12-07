import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.RowSchedule
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.CarriedRegisters

/-! # Exact modular output words for the denominator-clearing sum -/

namespace RelativizedClasses

open scoped BigOperators

/-- Route the low word of each numerator row into the padded summation bank. -/
def fractionSumCoreRoute (q t wire : ℕ) : AddressedGate :=
  let j := wire / (carryAdderSchedule q).width
  let k := wire % (carryAdderSchedule q).width
  if j < 2 ^ t ∧ k < 2 ^ q then .copy (j * (wordProductBank q t).width + k)
  else .constant false

/-- Keep the intact denominator row alongside the summation bank. -/
def fractionSumRetainRoute (q t wire : ℕ) : AddressedGate :=
  .copy (2 ^ t * (wordProductBank q t).width + wire)

/-- The added workspace preserves a full denominator word. -/
abbrev fractionSumStage (q t : ℕ) : LayerSchedule :=
  (fractionRowSchedule q t).routeInto ((wordSumSchedule q).carryAlong (2 ^ q))
    ((wordSumSchedule q).carryRoute (fractionSumCoreRoute q t) (fractionSumRetainRoute q t))

/-- Gather the two final words. -/
def fractionSumOutputRoute (q wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q then .copy wire else .copy ((wordSumSchedule q).width + (wire - 2 ^ q))

/-- Compute the numerator and denominator without division or normalization. -/
abbrev fractionSumSchedule (q t : ℕ) : LayerSchedule :=
  (fractionSumStage q t).routeInto (bitSource (2 * 2 ^ q)) (fractionSumOutputRoute q)

private def fractionSumTerms {q t : ℕ} (a b : Fin (2 ^ t) → ZMod (2 ^ (2 ^ q)))
    (j : ℕ) : ZMod (2 ^ (2 ^ q)) :=
  if j < 2 ^ t then ∏ k : Fin (2 ^ t), if j = k.val then a k else b k else 0

/-- Only the low word of each block contains its corresponding summand. -/
theorem wordSumInputs_bit {q : ℕ} (values : ℕ → ZMod (2 ^ (2 ^ q)))
    (j : Fin (2 ^ q)) (k : Fin (carryAdderSchedule q).width) :
    wordSumInputs values ⟨j.val * (carryAdderSchedule q).width + k.val, block_address_lt j k⟩ =
      if h : k.val < 2 ^ q then modularBit (values j.val) ⟨k.val, h⟩ else false := by
  simp only [wordSumInputs, LayerSchedule.packBlocks, block_address_div j k, block_address_mod j k]
  by_cases hk : k.val < 2 ^ q
  · have h : k.val < (carryAdderSchedule q).literalCount := by change k.val < 2 * 2 ^ q; omega
    rw [dite_eq_left h, dite_eq_left hk]
    simp only [carryInputs, dite_eq_left hk]
  · rw [dite_eq_right hk]
    by_cases h : k.val < (carryAdderSchedule q).literalCount
    · rw [dite_eq_left h]
      simp only [carryInputs, dite_eq_right hk]
    · rw [dite_eq_right h]

private theorem fractionSumCoreRoute_packed {q t : ℕ}
    (a b : Fin (2 ^ t) → ZMod (2 ^ (2 ^ q))) :
    (fun w : Fin (wordSumSchedule q).literalCount =>
      (fractionSumCoreRoute q t w.val).eval
        ((fractionRowSchedule q t).contents (fractionRowInputs a b) (fractionRowSchedule q
          t).depth)) =
      wordSumInputs (fractionSumTerms a b) := by
  funext wire
  obtain ⟨j, k, hw⟩ := exists_block_address wire
  have he : wire = ⟨j.val * (carryAdderSchedule q).width + k.val, block_address_lt j k⟩ :=
    Fin.ext hw
  rw [he, wordSumInputs_bit]
  simp only [fractionSumCoreRoute, block_address_div j k, block_address_mod j k]
  by_cases hk : k.val < 2 ^ q
  · rw [dite_eq_left hk]
    by_cases hj : j.val < 2 ^ t
    · rw [ite_eq_left ⟨hj, hk⟩, AddressedGate.eval, fractionSumTerms, ite_eq_left hj]
      let row : Fin (2 ^ t + 1) := ⟨j.val, by omega⟩
      exact fractionRowSchedule_contents a b row ⟨k.val, hk⟩
    · rw [ite_eq_right (fun h => hj h.1), AddressedGate.eval, fractionSumTerms, ite_eq_right hj]
      simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
  · rw [ite_eq_right (fun h => hk h.2), AddressedGate.eval, dite_eq_right hk]

private theorem fractionSumRetainRoute_packed {q t : ℕ} (a b : Fin (2 ^ t) → ZMod (2 ^ (2 ^ q))) :
    (fun w : Fin (2 ^ q) => (fractionSumRetainRoute q t w.val).eval
      ((fractionRowSchedule q t).contents (fractionRowInputs a b) (fractionRowSchedule q
        t).depth)) =
    modularBit (∏ j, b j) := by
  funext i
  change (fractionRowSchedule q t).contents (fractionRowInputs a b) (fractionRowSchedule q t).depth
    ((Fin.last (2 ^ t)).val * (wordProductBank q t).width + i.val) = _
  rw [fractionRowSchedule_contents]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact ite_eq_right (by have hj := j.isLt; change 2 ^ t ≠ j.val; omega)

private theorem sum_fractionSumTerms {q t : ℕ} (ht : t ≤ q)
    (a b : Fin (2 ^ t) → ZMod (2 ^ (2 ^ q))) :
    (∑ j ∈ Finset.range (2 ^ q), fractionSumTerms a b j) =
      ∑ j : Fin (2 ^ t), ∏ k : Fin (2 ^ t), if j.val = k.val then a k else b k := by
  have hs : Finset.range (2 ^ t) ⊆ Finset.range (2 ^ q) :=
    Finset.range_subset_range.mpr (Nat.pow_le_pow_right (by decide) ht)
  calc
    _ = ∑ j ∈ Finset.range (2 ^ t), fractionSumTerms a b j :=
      (Finset.sum_subset hs fun j _ hj =>
        ite_eq_right (show ¬ j < 2 ^ t from fun h => hj (Finset.mem_range.mpr h))).symm
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      exact ite_eq_left j.isLt

private theorem fractionSumStage_correct {q t : ℕ} (ht : t ≤ q)
    (a b : Fin (2 ^ t) → ZMod (2 ^ (2 ^ q))) (i : Fin (2 ^ q)) :
    let s := fractionSumStage q t
    s.contents (fractionRowInputs a b) s.depth i.val =
      modularBit (∑ j : Fin (2 ^ t), ∏ k : Fin (2 ^ t), if j.val = k.val then a k else b k) i ∧
    s.contents (fractionRowInputs a b) s.depth ((wordSumSchedule q).width + i.val) =
      modularBit (∏ k, b k) i := by
  dsimp only
  change ((fractionRowSchedule q t).routeInto ((wordSumSchedule q).carryAlong (2 ^ q))
    ((wordSumSchedule q).carryRoute (fractionSumCoreRoute q t) (fractionSumRetainRoute q
      t))).contents
      (fractionRowInputs a b) _ i.val = _ ∧ _
  rw [LayerSchedule.routeCarryAlong_contents, fractionSumCoreRoute_packed,
    fractionSumRetainRoute_packed]
  constructor
  · rw [LayerSchedule.carryAlong_core _ _ _ (i.isLt.trans_le (wordSumSchedule q).resultCount_le),
      ← LayerSchedule.eval_eq_contents, wordSumSchedule_eval, sum_fractionSumTerms ht]
  · exact LayerSchedule.carryAlong_retained _ _ _ le_rfl _

/-- The final pair of words holds the exact modular numerator sum and denominator. -/
theorem fractionSumSchedule_eval {q t : ℕ} (ht : t ≤ q)
    (a b : Fin (2 ^ t) → ZMod (2 ^ (2 ^ q))) (i : Fin (2 * 2 ^ q)) :
    (fractionSumSchedule q t).circuit.eval (fractionRowInputs a b) i =
      carryInputs (modularBit (∑ j : Fin (2 ^ t), ∏ k : Fin (2 ^ t),
        if j.val = k.val then a k else b k)) (modularBit (∏ k, b k)) i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change (bitSource _).contents _ 0 i.val = _
  rw [bitSource_contents]
  by_cases h : i.val < 2 ^ q
  · simp only [fractionSumOutputRoute, ite_eq_left h, AddressedGate.eval, carryInputs,
    dite_eq_left h]
    exact (fractionSumStage_correct ht a b ⟨i.val, h⟩).1
  · simp only [fractionSumOutputRoute, ite_eq_right h, AddressedGate.eval, carryInputs,
    dite_eq_right h]
    exact (fractionSumStage_correct ht a b ⟨i.val - 2 ^ q, by have hi := i.isLt; omega⟩).2

end RelativizedClasses
