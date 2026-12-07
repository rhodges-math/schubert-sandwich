import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.Bank

/-! # Exact operands of the modular outer deformation -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

namespace OuterPencilAddress

/-- A surviving zero-order coefficient uses the stationary polynomial.
At order one the first operand is the pure-power perturbation. -/
def firstOperand {q : ℕ} (a : OuterPencilAddress) (P : ℕ → Word q) (Q : Word q) : Word q :=
  if a.active then if a.outer = 0 then P a.priorIndex else Q else 0

/-- The stationary coefficient is subtracted only at outer order one. -/
def secondOperand {q : ℕ} (a : OuterPencilAddress) (P : ℕ → Word q) : Word q :=
  if a.active && decide (a.outer = 1) then P a.priorIndex else 0

end OuterPencilAddress

/-- The subtraction gates pack the exact first and second words for one equation coefficient. -/
theorem outerPencilSubtractRoute_eval {q n base : ℕ} (P : ℕ → Word q) (Q : ℕ → Word q)
    (perturbation : ℕ → ℕ → ℕ → AddressedGate) (read : ℕ → Bool)
    (hP : ∀ (address : ℕ) (bit : Fin (2 ^ q)),
      read (address * 2 ^ q + bit.val) = modularBit (P address) bit)
    (hQ : ∀ (position : ℕ) (bit : Fin (2 ^ q)),
      (perturbation position (outerPencilAddress q n base position).shiftedSpatial
        bit.val).eval read =
        modularBit (Q position) bit)
    (pos : Fin (outerPencilWords q n base)) (i : Fin (wordSubtractSchedule q).width) :
    let S := wordSubtractSchedule q
    let a := outerPencilAddress q n base pos.val
    (outerPencilSubtractRoute q n base perturbation (pos.val * S.width + i.val)).eval read =
      S.contents (carryInputs (modularBit (a.firstOperand P (Q pos.val)))
        (modularBit (a.secondOperand P))) 0 i.val := by
  intro S a
  have hd : (pos.val * S.width + i.val) / S.width = pos.val := block_address_div pos i
  have hr : (pos.val * S.width + i.val) % S.width = i.val := block_address_mod pos i
  change (outerPencilSubtractRoute q n base perturbation (pos.val * S.width + i.val)).eval read = _
  dsimp only [outerPencilSubtractRoute]
  rw [hd, hr]
  change ((if a.active then
    if i.val < 2 ^ q then
      if a.outer = 0 then AddressedGate.copy (a.priorIndex * 2 ^ q + i.val)
      else perturbation pos.val a.shiftedSpatial i.val
    else if i.val < 2 * 2 ^ q ∧ a.outer = 1 then AddressedGate.copy (a.priorIndex * 2 ^ q +
      (i.val - 2 ^ q))
    else AddressedGate.constant false
  else AddressedGate.constant false).eval read) = _
  have hl : S.literalCount = 2 * 2 ^ q := rfl
  by_cases h : a.active = true
  · rw [ite_eq_left h, LayerSchedule.contents]
    by_cases h₁ : i.val < 2 ^ q
    · have h₂ : i.val < S.literalCount := by rw [hl]; omega
      rw [ite_eq_left h₁, dite_eq_left h₂, carryInputs, dite_eq_left h₁]
      by_cases h₀ : a.outer = 0
      · rw [ite_eq_left h₀, OuterPencilAddress.firstOperand, ite_eq_left h, ite_eq_left h₀]
        exact hP a.priorIndex ⟨i.val, h₁⟩
      · rw [ite_eq_right h₀, OuterPencilAddress.firstOperand, ite_eq_left h, ite_eq_right h₀]
        exact hQ pos.val ⟨i.val, h₁⟩
    · rw [ite_eq_right h₁]
      by_cases h₂ : i.val < 2 * 2 ^ q
      · have h₃ : i.val < S.literalCount := hl ▸ h₂
        rw [dite_eq_left h₃, carryInputs, dite_eq_right h₁]
        by_cases h₄ : a.outer = 1
        · simp only [h₂, h₄, and_self, ite_true, AddressedGate.eval,
            OuterPencilAddress.secondOperand, h, decide_true, Bool.and_self]
          exact hP a.priorIndex ⟨i.val - 2 ^ q, by omega⟩
        · simp only [h₄, and_false, ite_false, AddressedGate.eval,
            OuterPencilAddress.secondOperand, h, decide_false, Bool.true_and, Bool.false_eq_true,
            modularBit, ZMod.val_zero, Nat.zero_testBit]
      · have h₃ : ¬i.val < S.literalCount := hl ▸ h₂
        rw [ite_eq_right (fun hh => h₂ hh.1), AddressedGate.eval, dite_eq_right h₃]
  · rw [ite_eq_right h, AddressedGate.eval, LayerSchedule.contents]
    by_cases h₂ : i.val < S.literalCount
    · rw [dite_eq_left h₂, OuterPencilAddress.firstOperand, ite_eq_right h]
      have h' : a.active = false := Bool.eq_false_of_not_eq_true h
      simp only [OuterPencilAddress.secondOperand, h', Bool.false_and, Bool.false_eq_true,
        ite_false, modularBit, ZMod.val_zero, Nat.zero_testBit, carryInputs, dite_eq_ite, ite_self]
    · rw [dite_eq_right h₂]

end RelativizedClasses
