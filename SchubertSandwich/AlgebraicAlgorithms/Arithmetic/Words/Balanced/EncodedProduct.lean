import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.WordRounds
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleRouting

/-! # Ordered products of arbitrary fixed-length encodings -/

namespace RelativizedClasses

variable {A : Type*}

private def adjacentProductLevel [Mul A] {n : ℕ} (values : ℕ → A) : ℕ → Fin n → A
  | 0, block => values block.val
  | r + 1, block => adjacentProductLevel values r (productLeftBlock block) *
      adjacentProductLevel values r (productRightBlock block)

private theorem adjacentProductLevel_eq_listProd [Monoid A] {n : ℕ} (values : ℕ → A)
    (r : ℕ) (b : Fin n) (h : (b.val + 1) * 2 ^ r ≤ n) :
    adjacentProductLevel values r b = ((List.range' (b.val * 2 ^ r) (2 ^ r)).map values).prod := by
  induction r generalizing b with
  | zero => simp [adjacentProductLevel]
  | succ r ih =>
    let w := 2 ^ r
    have hw : 0 < w := Nat.two_pow_pos _
    have h₂ : (2 * b.val + 2) * w ≤ n := by
      convert h using 1
      rw [pow_succ]
      dsimp only [w]
      ring
    have hN : 2 * b.val + 2 ≤ n := (Nat.le_mul_of_pos_right _ hw).trans h₂
    have hl : (productLeftBlock b).val = 2 * b.val := Nat.mod_eq_of_lt (by omega)
    have hr : (productRightBlock b).val = 2 * b.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hleft : ((productLeftBlock b).val + 1) * w ≤ n := by
      rw [hl]
      exact (Nat.mul_le_mul_right _ (by omega : 2 * b.val + 1 ≤ 2 * b.val + 2)).trans h₂
    have hright : ((productRightBlock b).val + 1) * w ≤ n := by rwa [hr]
    rw [adjacentProductLevel, ih (productLeftBlock b) hleft, ih (productRightBlock b) hright,
      hl, hr]
    rw [← List.prod_append, ← List.map_append]
    rw [Nat.add_mul, Nat.one_mul, List.range'_append_1]
    congr 3 <;> rw [pow_succ] <;> ring

/-- Reduce the fixed bank at the given bit width, keeping operand order. -/
abbrev encodedProductBank (bits t : ℕ) (s : LayerSchedule) (hresult : s.resultCount = bits)
    : LayerSchedule :=
  balancedBitTail bits t s (bitSource (2 ^ t * s.width)) hresult rfl

/-- The bank initially stores each encoded factor at the start of its block. -/
def encodedProductInputs {bits t : ℕ} (s : LayerSchedule) (hlit : s.literalCount = 2 * bits)
    (encode : A → Fin bits → Bool) (values : ℕ → A) (pad : A) :
    Fin (2 ^ t * s.width) → Bool :=
  s.packBlocks fun b => binaryBitInputs hlit (encode (values b.val)) (encode pad)

private theorem encodedProduct_boundary [Mul A] {bits t r : ℕ} (hr : r ≤ t) (hbits : 0 < bits)
    (s : LayerSchedule) (hlit : s.literalCount = 2 * bits) (hresult : s.resultCount = bits)
    (encode : A → Fin bits → Bool) (values : ℕ → A) (pad : A)
    (hmul : ∀ x y i, s.circuit.eval (binaryBitInputs hlit (encode x) (encode y))
      (Fin.cast hresult.symm i) = encode (x * y) i) (b : Fin (2 ^ t)) (i : Fin bits) :
    (encodedProductBank bits t s hresult).contents (encodedProductInputs s hlit encode values pad)
      (r * (s.depth + 1)) (b.val * s.width + i.val) = encode (adjacentProductLevel values r
        b) i := by
  let seed := bitSource (2 ^ t * s.width)
  induction r generalizing b i with
  | zero =>
    rw [Nat.zero_mul]
    let args := fun b : Fin (2 ^ t) => binaryBitInputs hlit (encode (values b.val)) (encode pad)
    let j : Fin s.width := ⟨i.val, i.isLt.trans_le (hresult ▸ s.resultCount_le)⟩
    change (s.replicate (2 ^ t)).contents (s.packBlocks args) 0 (b.val * s.width + j.val) = _
    rw [s.replicate_contents args 0 b j]
    have hi : i.val < s.literalCount := by rw [hlit]; have h := i.isLt; omega
    change s.contents (args b) 0 i.val = encode (values b.val) i
    simp only [LayerSchedule.contents, dite_eq_left hi, args, binaryBitInputs, carryInputs,
      Fin.val_cast, dite_eq_left i.isLt]
  | succ r ih =>
    have h := balancedBitTail_round (Nat.lt_of_succ_le hr) hbits s seed hlit hresult rfl
      (encodedProductInputs (t := t) s hlit encode values pad) encode (· * ·) hmul
      (adjacentProductLevel values r) (fun b j => by
        change (encodedProductBank bits t s hresult).contents _ (0 + r * (s.depth + 1))
          (b.val * s.width + j.val) = _
        rw [Nat.zero_add]
        exact ih (Nat.le_of_succ_le hr) b j) b i
    change (balancedBitTail bits t s seed hresult rfl).contents _
      ((r + 1) * (s.depth + 1)) (b.val * s.width + i.val) = _
    simpa only [show seed.depth = 0 from rfl, Nat.zero_add, adjacentProductLevel] using h

/-- The final prefix represents the ordered product of the whole input bank. -/
theorem encodedProductBank_eval [Monoid A] {bits t : ℕ} (hbits : 0 < bits)
    (s : LayerSchedule) (hlit : s.literalCount = 2 * bits) (hresult : s.resultCount = bits)
    (encode : A → Fin bits → Bool) (values : ℕ → A) (pad : A)
    (hmul : ∀ x y i, s.circuit.eval (binaryBitInputs hlit (encode x) (encode y))
      (Fin.cast hresult.symm i) = encode (x * y) i) (i : Fin bits) :
    (encodedProductBank bits t s hresult).circuit.eval (encodedProductInputs s hlit encode
      values pad) i =
      encode (((List.range (2 ^ t)).map values).prod) i := by
  rw [LayerSchedule.eval_eq_contents]
  have h := encodedProduct_boundary (t := t) le_rfl hbits s hlit hresult encode values pad hmul
    (0 : Fin (2 ^ t)) i
  rw [adjacentProductLevel_eq_listProd _ _ _ (by simp)] at h
  simpa only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, ← List.range_eq_range'] using h

end RelativizedClasses
