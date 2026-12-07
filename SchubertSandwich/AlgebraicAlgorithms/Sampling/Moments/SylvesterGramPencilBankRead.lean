import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.SylvesterGramPencilBank
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.SylvesterGramPencilBankAlgebra

/-! # Exact modular readback of the packed characteristic pencil entries -/

namespace RelativizedClasses

open PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem square_dimension_pos {n entry : ℕ} (he : entry < n * n) : 0 < n := by
  by_contra! h
  have hn : n = 0 := by omega
  simp [hn] at he

private noncomputable def gramPencilArgs {q b n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ)) (base : ℕ)
    (entry : Fin (2 ^ q)) : Fin (densePolynomialLinearOp q true).literalCount → Bool :=
  if he : entry.val < n * n then
    let i : Fin n := ⟨entry.val / n, (Nat.div_lt_iff_lt_mul (square_dimension_pos he)).2 he⟩
    let j : Fin n := ⟨entry.val % n, Nat.mod_lt _ (square_dimension_pos he)⟩
    carryInputs (polynomialPrefixBits (gramPencilDiagonal i j))
      (polynomialPrefixBits (gramPencilShift q base (A i j)))
  else fun _ => false

private theorem gramPencilArgs_cell {q b n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ)) (base : ℕ)
    (i j : Fin n) (entry : Fin (2 ^ q)) (he : entry.val = i.val * n + j.val) :
    gramPencilArgs A base entry = carryInputs (polynomialPrefixBits (gramPencilDiagonal i j))
      (polynomialPrefixBits (gramPencilShift q base (A i j))) := by
  unfold gramPencilArgs
  have hActive : entry.val < n * n := by simpa only [he] using block_address_lt i j
  rw [dite_eq_left hActive]
  have hi : entry.val / n = i.val := by rw [he, block_address_div i j]
  have hj : entry.val % n = j.val := by rw [he, block_address_mod i j]
  have hi' : (⟨entry.val / n, (Nat.div_lt_iff_lt_mul (square_dimension_pos hActive)).2 hActive⟩ :
      Fin n) = i := Fin.ext hi
  have hj' : (⟨entry.val % n, Nat.mod_lt _ (square_dimension_pos hActive)⟩ :
      Fin n) = j := Fin.ext hj
  rw [hi', hj']

private theorem coefficientAddress_eq_firstWord {q : ℕ} {slot : ℕ}
    (degree bit : Fin (2 ^ q)) (h : slot = degree.val * 2 ^ q + bit.val) :
    slot = 2 ^ q ↔ degree.val = 1 ∧ bit.val = 0 := by
  constructor
  · intro hslot
    have hd := congrArg (fun x : ℕ => x / 2 ^ q) hslot
    have hb := congrArg (fun x : ℕ => x % 2 ^ q) hslot
    rw [h, block_address_div, Nat.div_self (Nat.two_pow_pos q)] at hd
    rw [h, block_address_mod, Nat.mod_self] at hb
    exact ⟨hd, hb⟩
  · rintro ⟨hd, hb⟩
    simp [h, hd, hb]

private theorem gramPencilOperands_cell {q b n base : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ)) (hb : 0 < base)
    (bank : ℕ → Bool) (offset stride : ℕ)
    (hRead : ∀ (i j : Fin n) (degree bit : Fin (2 ^ q)),
      bank (offset + ((i.val * n + j.val) * stride + (degree.val * 2 ^ q + bit.val))) =
        modularBit ((radixPolynomial base (A i j)).coeff degree.val : Word q) bit)
    (i j : Fin n) (entry : Fin (2 ^ q)) (he : entry.val = i.val * n + j.val)
    (slot : Fin (densePolynomialLinearOp q true).literalCount) :
    (gramPencilOperandsRoute q n base offset stride
      (entry.val * (densePolynomialLinearOp q true).width + slot.val)).eval bank =
      gramPencilArgs A base entry slot := by
  let S := densePolynomialLinearOp q true
  let N := 2 ^ q
  let W := N * N
  let localSlot := slot.castLE S.literalCount_le
  have hActive : entry.val < n * n := by simpa only [he] using block_address_lt i j
  have hSlot : slot.val < 2 * W := slot.isLt
  have hi : entry.val / n = i.val := by rw [he, block_address_div i j]
  have hj : entry.val % n = j.val := by rw [he, block_address_mod i j]
  have hRoute : gramPencilOperandsRoute q n base offset stride
      (entry.val * S.width + slot.val) =
      gramPencilOperandGate q n base offset stride entry.val slot.val := by
    simpa only [localSlot, Fin.val_castLE] using gramPencilOperandsRoute_block
      (n := n) (base := base) (offset := offset) (stride := stride) entry localSlot
  rw [hRoute]
  simp only [gramPencilOperandGate]
  rw [gramPencilArgs_cell A base i j entry he]
  by_cases hs : slot.val < W
  · rw [ite_eq_left hs, AddressedGate.eval]
    have hs₀ : slot.val < 2 ^ q * 2 ^ q := hs
    let ix : Fin (2 ^ q * 2 ^ q) := ⟨slot.val, hs₀⟩
    rw [hi, hj, carryInputs, dite_eq_left hs₀]
    obtain ⟨degree, bit, hs'⟩ := exists_block_address ix
    change slot.val = degree.val * 2 ^ q + bit.val at hs'
    have hAddress := coefficientAddress_eq_firstWord degree bit hs'
    change decide (entry.val < n * n ∧ i.val = j.val ∧ slot.val = 2 ^ q) =
      polynomialPrefixBits (gramPencilDiagonal i j) ix
    rw [show ix = polynomialPrefixAddress degree bit from Fin.ext hs', gramPencilDiagonal_bit]
    simp only [hActive, hAddress, true_and, Fin.ext_iff]
  · rw [ite_eq_right hs, ite_eq_left ⟨hSlot, hActive⟩]
    have hs₀ : ¬ slot.val < 2 ^ q * 2 ^ q := hs
    have hSub : slot.val - W < W := by omega
    let ix : Fin (2 ^ q * 2 ^ q) := ⟨slot.val - W, hSub⟩
    obtain ⟨degree, bit, hs'⟩ := exists_block_address ix
    change slot.val - W = degree.val * N + bit.val at hs'
    have hd : (slot.val - W) / N = degree.val := by rw [hs', block_address_div degree bit]
    have hbit : (slot.val - W) % N = bit.val := by rw [hs', block_address_mod degree bit]
    change (if (slot.val - W) / N % base = 0 then
      AddressedGate.copy (offset + (entry.val * stride +
        (((slot.val - W) / N / base) * N + (slot.val - W) % N))) else
      AddressedGate.constant false).eval bank =
      carryInputs _ _ _
    rw [hd, hbit, carryInputs, dite_eq_right hs₀]
    change _ = polynomialPrefixBits (gramPencilShift q base (A i j)) ix
    rw [show ix = polynomialPrefixAddress degree bit from Fin.ext hs', gramPencilShift_bit hb]
    by_cases h : degree.val % base = 0
    · rw [ite_eq_left h, ite_eq_left h, AddressedGate.eval, he]
      exact hRead i j ⟨degree.val / base, (Nat.div_le_self _ _).trans_lt degree.isLt⟩ bit
    · rw [ite_eq_right h, ite_eq_right h, AddressedGate.eval]

private theorem gramPencilOperands_pack {q b n base : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ))
    (hb : 0 < base) (bank : ℕ → Bool) (offset stride : ℕ)
    (hRead : ∀ (i j : Fin n) (degree bit : Fin (2 ^ q)),
      bank (offset + ((i.val * n + j.val) * stride + (degree.val * 2 ^ q + bit.val))) =
        modularBit ((radixPolynomial base (A i j)).coeff degree.val : Word q) bit) :
    (fun wire : Fin ((densePolynomialLinearOp q true).replicate (2 ^ q)).literalCount =>
      (gramPencilOperandsRoute q n base offset stride wire.val).eval bank) =
    (densePolynomialLinearOp q true).packBlocks (gramPencilArgs A base) := by
  funext wire
  let S := densePolynomialLinearOp q true
  obtain ⟨entry, slot, hw⟩ := exists_block_address wire
  rw [show wire = ⟨entry.val * S.width + slot.val, block_address_lt entry slot⟩ from Fin.ext hw]
  rw [LayerSchedule.packBlocks_at]
  by_cases hs : slot.val < S.literalCount
  · rw [dite_eq_left hs]
    by_cases he : entry.val < n * n
    · obtain ⟨i, j, hcell⟩ := exists_block_address (⟨entry.val, he⟩ : Fin (n * n))
      exact gramPencilOperands_cell A hb bank offset stride hRead i j entry hcell ⟨slot.val, hs⟩
    · rw [gramPencilOperandsRoute_block]
      simp only [gramPencilArgs, dite_eq_right he]
      have hOpen : ¬ (slot.val < 2 * (2 ^ q * 2 ^ q) ∧ entry.val < n * n) := by simp [he]
      by_cases h : slot.val < 2 ^ q * 2 ^ q
      · simp [gramPencilOperandGate, h, he, AddressedGate.eval]
      · simp [gramPencilOperandGate, h, hOpen, AddressedGate.eval]
  · rw [dite_eq_right hs, gramPencilOperandsRoute_block]
    have hlit : S.literalCount = 2 * (2 ^ q * 2 ^ q) := rfl
    rw [hlit] at hs
    have hSmall : ¬ slot.val < 2 ^ q * 2 ^ q := by omega
    simp [gramPencilOperandGate, hSmall, hs, AddressedGate.eval]

/-- Each terminal entry is exactly the radix prefix of the characteristic pencil. -/
theorem gramPencilBank_contents {q b n base : ℕ} {source : LayerSchedule}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ)) (hb : 0 < base)
    (fit : n * n ≤ 2 ^ q) (input : Fin source.literalCount → Bool)
    (offset stride : ℕ)
    (hRead : ∀ (i j : Fin n) (degree bit : Fin (2 ^ q)),
      source.contents input source.depth
        (offset + ((i.val * n + j.val) * stride + (degree.val * 2 ^ q + bit.val))) =
          modularBit ((radixPolynomial base (A i j)).coeff degree.val : Word q) bit)
    (i j : Fin n) (degree bit : Fin (2 ^ q)) :
    let S := gramPencilBank source q n base offset stride
    S.contents input S.depth ((i.val * n + j.val) * (densePolynomialLinearOp q true).width +
      (polynomialPrefixAddress degree bit).val) =
        polynomialPrefixBits (radixWordPolynomial base (flattenedCharPencil A i j))
          (polynomialPrefixAddress degree bit) := by
  let E := densePolynomialLinearOp q true
  let entry : Fin (2 ^ q) := ⟨_, (block_address_lt i j).trans_le fit⟩
  let addr := polynomialPrefixAddress degree bit
  let wire : Fin E.width := addr.castLE E.resultCount_le
  intro S
  change (gramPencilBank source q n base offset stride).contents input _
    (entry.val * E.width + wire.val) = _
  rw [LayerSchedule.routeInto_contents, gramPencilOperands_pack A hb _ offset stride hRead]
  rw [E.replicate_contents (gramPencilArgs A base) E.depth entry wire,
    gramPencilArgs_cell A base i j entry rfl, gramPencil_sub, polynomialPrefixBits_at]
  exact (E.eval_eq_contents _ addr).symm.trans (densePolynomialLinearOp_eval true _ _ degree bit)

end RelativizedClasses
