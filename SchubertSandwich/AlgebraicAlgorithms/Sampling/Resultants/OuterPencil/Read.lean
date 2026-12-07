import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.SubtractRead

/-! # The outer deformation multiplied by the derivative digit -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The final product is the selected difference times the derivative digit. -/
theorem outerPencilBank_coeff {q n base : ℕ} (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (P : ℕ → Word q) (Q : ℕ → Word q) (perturbation : ℕ → ℕ → ℕ → AddressedGate)
    (hP : ∀ (address : ℕ) (bit : Fin (2 ^ q)),
      S.contents input S.depth (address * 2 ^ q + bit.val) = modularBit (P address) bit)
    (hQ : ∀ (position : ℕ) (bit : Fin (2 ^ q)),
      (perturbation position (outerPencilAddress q n base position).shiftedSpatial bit.val).eval
        (S.contents input S.depth) = modularBit (Q position) bit)
    (pos : Fin (outerPencilWords q n base)) (bit : Fin (2 ^ q)) :
    let C := outerPencilBank S q n base perturbation
    let a := outerPencilAddress q n base pos.val
    C.contents input C.depth (pos.val * (productSchedule q).width + bit.val) =
      modularBit ((a.firstOperand P (Q pos.val) - a.secondOperand P) * (a.degreeFactor : Word
        q)) bit := by
  intro C a
  let T := wordSubtractSchedule q
  let M := productSchedule q
  let count := outerPencilWords q n base
  let D := S.routeInto (T.replicate count) (outerPencilSubtractRoute q n base perturbation)
  let sub (j : ℕ) : Word q :=
    let e := outerPencilAddress q n base j
    e.firstOperand P (Q j) - e.secondOperand P
  let factor (j : ℕ) : Word q := (outerPencilAddress q n base j).degreeFactor
  let operands (j : Fin count) := carryInputs (modularBit (sub j.val)) (modularBit (factor j.val))
  have hRoute : (fun i : Fin (M.replicate count).literalCount =>
      (outerPencilProductRoute q n base i.val).eval (D.contents input D.depth)) = M.packBlocks
        operands := by
    funext i
    obtain ⟨j, k, h⟩ := exists_block_address i
    rw [h]
    rw [show outerPencilProductRoute q n base (j.val * M.width + k.val) =
        (if k.val < 2 ^ q then AddressedGate.copy (j.val * T.width + k.val)
          else if k.val < 2 * 2 ^ q then
            .constant ((outerPencilAddress q n base j.val).degreeFactor.testBit (k.val - 2 ^ q))
          else .constant false) from by
      dsimp only [outerPencilProductRoute]
      rw [block_address_div j k, block_address_mod j k]]
    simp only [LayerSchedule.packBlocks, h, block_address_div j k, block_address_mod j k]
    by_cases hK : k.val < 2 * 2 ^ q
    · have hLit : k.val < M.literalCount := hK
      rw [dite_eq_left hLit]
      dsimp only [operands]
      rw [carryInputs]
      by_cases hbit : k.val < 2 ^ q
      · rw [ite_eq_left hbit, dite_eq_left hbit, AddressedGate.eval]
        exact outerPencilSubtract_contents S input P Q perturbation hP hQ j ⟨k.val, hbit⟩
      · rw [ite_eq_right hbit, dite_eq_right hbit, ite_eq_left hK, AddressedGate.eval]
        let b : Fin (2 ^ q) := ⟨k.val - 2 ^ q, by omega⟩
        exact (modularBit_natCast (outerPencilAddress q n base j.val).degreeFactor b).symm
    · have hLit : ¬ k.val < M.literalCount := hK
      have hbit : ¬ k.val < 2 ^ q := by omega
      rw [dite_eq_right hLit, ite_eq_right hbit, ite_eq_right hK, AddressedGate.eval]
  change (D.routeInto (M.replicate count) (outerPencilProductRoute q n base)).contents input
    C.depth _ = _
  rw [LayerSchedule.routeInto_contents, hRoute]
  let bit' := bit.castLE M.resultCount_le
  exact (M.replicate_contents operands M.depth pos bit').trans
    ((M.eval_eq_contents (operands pos) bit).symm.trans (productSchedule_eval _ _ bit))

end RelativizedClasses
