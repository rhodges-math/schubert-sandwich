import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.LayerSchedule
import Mathlib.Tactic.Ring

/-! # Balanced disjunction of a register bank -/

namespace RelativizedClasses

/-- Reduce adjacent pairs of bits in logarithmically many layers. -/
abbrev balancedDisjunction (q : ℕ) : LayerSchedule where
  width := 2 ^ q
  depth := q
  literalCount := 2 ^ q
  resultCount := 1
  literalCount_le := le_rfl
  resultCount_le := Nat.one_le_two_pow
  gate _ wire := .disj ((2 * wire) % (2 ^ q)) ((2 * wire + 1) % (2 ^ q))

private theorem balancedDisjunction_block {q r : ℕ} (hr : r ≤ q) (input : Fin (2 ^ q) → Bool)
    (block : ℕ) (hb : (block + 1) * 2 ^ r ≤ 2 ^ q) :
    (balancedDisjunction q).contents input r block = true ↔
      ∃ j : Fin (2 ^ q), block * 2 ^ r ≤ j.val ∧ j.val < (block + 1) * 2 ^ r ∧ input j = true := by
  induction r generalizing block with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hb ⊢
    have hblock : block < 2 ^ q := by omega
    change (if h : block < 2 ^ q then input ⟨block, h⟩ else false) = true ↔ _
    rw [dite_eq_left hblock]
    constructor
    · intro h
      exact ⟨⟨block, hblock⟩, le_rfl, Nat.lt_succ_self _, h⟩
    · rintro ⟨j, hlo, hhi, h⟩
      have he : j = (⟨block, hblock⟩ : Fin (2 ^ q)) := Fin.ext (by
        change j.val = block
        omega)
      exact he ▸ h
  | succ r ih =>
    let n := 2 ^ q
    let w := 2 ^ r
    have hw : 0 < w := Nat.two_pow_pos _
    have hsum : (block + 1) * 2 ^ (r + 1) = (2 * block + 2) * w := by rw [pow_succ]; dsimp [w]; ring
    have hfirst : block * 2 ^ (r + 1) = (2 * block) * w := by rw [pow_succ]; dsimp [w]; ring
    rw [hsum] at hb
    have hpair : 2 * block + 2 ≤ n := (Nat.le_mul_of_pos_right _ hw).trans hb
    have hb₀ : (2 * block + 1) * w ≤ n :=
      (Nat.mul_le_mul_right _ (by omega : 2 * block + 1 ≤ 2 * block + 2)).trans hb
    have hr' : r < q := by omega
    have hblock : block < n := by omega
    change ((if r < q ∧ block < n then
      ((balancedDisjunction q).contents input r ((2 * block) % n) ||
        (balancedDisjunction q).contents input r ((2 * block + 1) % n)) else false) = true) ↔ _
    rw [ite_eq_left ⟨hr', hblock⟩, Bool.or_eq_true, Nat.mod_eq_of_lt (by omega : 2 * block < n),
      Nat.mod_eq_of_lt (by omega : 2 * block + 1 < n),
      ih hr'.le _ hb₀, ih hr'.le _ hb, hsum, hfirst]
    constructor
    · rintro (⟨j, hlo, hhi, h⟩ | ⟨j, hlo, hhi, h⟩)
      · exact ⟨j, hlo, hhi.trans_le (Nat.mul_le_mul_right w (by omega)), h⟩
      · exact ⟨j, (Nat.mul_le_mul_right w (by omega : 2 * block ≤ 2 * block + 1)).trans hlo, hhi, h⟩
    · rintro ⟨j, hlo, hhi, h⟩
      by_cases hm : j.val < (2 * block + 1) * w
      · exact Or.inl ⟨j, hlo, hm, h⟩
      · exact Or.inr ⟨j, le_of_not_gt hm, hhi, h⟩

/-- The first bit is the disjunction of the full input bank. -/
theorem balancedDisjunction_eval {q : ℕ} (input : Fin (2 ^ q) → Bool) :
    (balancedDisjunction q).circuit.eval input 0 = decide (∃ j, input j = true) := by
  apply Bool.eq_iff_iff.mpr
  rw [LayerSchedule.eval_eq_contents, decide_eq_true_eq]
  have h := balancedDisjunction_block (q := q) (r := q) le_rfl input 0 (by simp)
  simpa only [Fin.val_zero, zero_mul, zero_add, one_mul, Nat.zero_le, true_and, Fin.isLt] using h

end RelativizedClasses
