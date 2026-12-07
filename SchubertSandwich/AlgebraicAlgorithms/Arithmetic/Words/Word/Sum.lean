import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Product.CircuitCorrect

/-! # Balanced parallel sums of fixed-width modular words -/

namespace RelativizedClasses

/-- Reduce adjacent pairs of a cyclic bank of words. -/
def wordSumLevel {n : ℕ} {R : Type*} [Add R] (values : ℕ → R) : ℕ → Fin n → R
  | 0, block => values block.val
  | level + 1, block => wordSumLevel values level (productLeftBlock block) +
      wordSumLevel values level (productRightBlock block)

/-- Each full block holds the sum of its contiguous part of the bank. -/
theorem wordSumLevel_eq_sum {n : ℕ} {R : Type*} [AddCommMonoid R] (values : ℕ → R)
    (level : ℕ) (block : Fin n) (hblock : (block.val + 1) * 2 ^ level ≤ n) :
    wordSumLevel values level block =
      ∑ j ∈ Finset.range (2 ^ level), values (block.val * 2 ^ level + j) := by
  induction level generalizing block with
  | zero => simp [wordSumLevel]
  | succ level ih =>
    let w := 2 ^ level
    have hw : 0 < w := Nat.two_pow_pos _
    have hs : (2 * block.val + 2) * w ≤ n := by
      convert hblock using 1
      rw [pow_succ]
      dsimp only [w]
      ring
    have hpair : 2 * block.val + 2 ≤ n := (Nat.le_mul_of_pos_right _ hw).trans hs
    have hl : (productLeftBlock block).val = 2 * block.val := Nat.mod_eq_of_lt (by omega)
    have hr : (productRightBlock block).val = 2 * block.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hleft : ((productLeftBlock block).val + 1) * w ≤ n := by
      rw [hl]
      exact (Nat.mul_le_mul_right _ (by omega : 2 * block.val + 1 ≤ 2 * block.val + 2)).trans hs
    have hright : ((productRightBlock block).val + 1) * w ≤ n := by rwa [hr]
    rw [wordSumLevel, ih _ hleft, ih _ hright, hl, hr, pow_succ, Nat.mul_two, Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      congr 1
      change 2 * block.val * w + j = block.val * (w + w) + j
      ring
    · apply Finset.sum_congr rfl
      intro j _
      congr 1
      change (2 * block.val + 1) * w + j = block.val * (w + w) + (w + j)
      ring

/-- The starting register array already holds all the packed summands. -/
abbrev wordSumSeed (q : ℕ) : LayerSchedule where
  width := 2 ^ q * (carryAdderSchedule q).width
  depth := 0
  literalCount := 2 ^ q * (carryAdderSchedule q).width
  resultCount := 2 ^ q * (carryAdderSchedule q).width
  literalCount_le := le_rfl
  resultCount_le := le_rfl
  gate _ _ := .constant false

/-- The same balanced addition rounds used in a multiplier sum an arbitrary bank. -/
abbrev wordSumSchedule (q : ℕ) : LayerSchedule := balancedSumTail q (wordSumSeed q) rfl

/-- Each summand occupies the low bits of its own block. -/
def wordSumInputs {q : ℕ} (values : ℕ → ZMod (2 ^ (2 ^ q))) :
    Fin (wordSumSchedule q).literalCount → Bool :=
  (carryAdderSchedule q).packBlocks fun b =>
    carryInputs (modularBit (values b.val)) (fun _ => false)

private theorem wordSumSchedule_boundary {q r : ℕ} (hr : r ≤ q)
    (values : ℕ → ZMod (2 ^ (2 ^ q))) (b i : Fin (2 ^ q)) :
    (wordSumSchedule q).contents (wordSumInputs values) (balancedSumBoundary q 0 r)
      (b.val * (carryAdderSchedule q).width + i.val) = modularBit (wordSumLevel values r b) i := by
  induction r generalizing b i with
  | zero =>
    simp only [balancedSumBoundary, Nat.zero_mul, Nat.add_zero]
    let A := carryAdderSchedule q
    let args := fun b : Fin (2 ^ q) => carryInputs (modularBit (values b.val)) (fun _ => false)
    let j : Fin A.width := ⟨i.val, i.isLt.trans_le A.resultCount_le⟩
    change (A.replicate (2 ^ q)).contents (A.packBlocks args) 0 (b.val * A.width + j.val) = _
    rw [A.replicate_contents args 0 b j]
    exact carryInputs_initial_left (modularBit (values b.val)) (fun _ => false) i
  | succ r ih =>
    exact balancedSumTail_round (Nat.lt_of_succ_le hr) (wordSumSeed q) rfl _ (wordSumLevel values r)
      (ih (Nat.le_of_succ_le hr)) b i

/-- The output is the exact sum of the bank modulo the word base. -/
theorem wordSumSchedule_eval {q : ℕ} (values : ℕ → ZMod (2 ^ (2 ^ q))) (i : Fin (2 ^ q)) :
    (wordSumSchedule q).circuit.eval (wordSumInputs values) i =
      modularBit (∑ j ∈ Finset.range (2 ^ q), values j) i := by
  rw [LayerSchedule.eval_eq_contents]
  have h := wordSumSchedule_boundary (q := q) (r := q) le_rfl values (0 : Fin (2 ^ q)) i
  rw [wordSumLevel_eq_sum values q _ (by simp)] at h
  change (wordSumSchedule q).contents _ (balancedSumBoundary q 0 q) i.val = _
  simpa only [Fin.val_zero, zero_mul, zero_add] using h

/-- The sum has logarithmically many rounds of the checked logarithmic-depth adder. -/
theorem wordSumSchedule_depth (q : ℕ) : (wordSumSchedule q).depth = q * (2 * q + 9) := by
  change 0 + q * ((carryAdderSchedule q).depth + 1) = _
  rw [carryAdder_depth, zero_add]

end RelativizedClasses
