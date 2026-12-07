import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.Operands

/-! # Exact word readout from the outer deformation subtraction bank -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The subtraction bank writes each modular bit of the addressed pencil difference. -/
theorem outerPencilSubtract_contents {q n base : ℕ} (S : LayerSchedule)
    (input : Fin S.literalCount → Bool) (P : ℕ → Word q) (Q : ℕ → Word q)
    (perturbation : ℕ → ℕ → ℕ → AddressedGate)
    (hP : ∀ (address : ℕ) (bit : Fin (2 ^ q)),
      S.contents input S.depth (address * 2 ^ q + bit.val) = modularBit (P address) bit)
    (hQ : ∀ (position : ℕ) (bit : Fin (2 ^ q)),
      (perturbation position (outerPencilAddress q n base position).shiftedSpatial bit.val).eval
        (S.contents input S.depth) = modularBit (Q position) bit)
    (pos : Fin (outerPencilWords q n base)) (bit : Fin (2 ^ q)) :
    let T := wordSubtractSchedule q
    let D := S.routeInto (T.replicate (outerPencilWords q n base)) (outerPencilSubtractRoute q n
      base perturbation)
    let a := outerPencilAddress q n base pos.val
    D.contents input D.depth (pos.val * T.width + bit.val) =
      modularBit (a.firstOperand P (Q pos.val) - a.secondOperand P) bit := by
  intro T D a
  let count := outerPencilWords q n base
  let operand (j : Fin count) :=
    let e := outerPencilAddress q n base j.val
    carryInputs (modularBit (e.firstOperand P (Q j.val))) (modularBit (e.secondOperand P))
  have hRoute : (fun i : Fin (T.replicate count).literalCount =>
      (outerPencilSubtractRoute q n base perturbation i.val).eval (S.contents input S.depth)) =
      T.packBlocks operand := by
    funext i
    obtain ⟨j, k, h⟩ := exists_block_address i
    have hpack : T.packBlocks operand i = T.contents (operand j) 0 k.val := by
      simp only [LayerSchedule.packBlocks, h, block_address_div, block_address_mod,
        LayerSchedule.contents]
    rw [hpack, h]
    exact outerPencilSubtractRoute_eval P Q perturbation (S.contents input S.depth) hP hQ j k
  change (S.routeInto (T.replicate count) (outerPencilSubtractRoute q n base perturbation)).contents
    input D.depth _ = _
  rw [LayerSchedule.routeInto_contents, hRoute]
  let bit' := bit.castLE T.resultCount_le
  exact (T.replicate_contents operand T.depth pos bit').trans
    ((T.eval_eq_contents (operand pos) bit).symm.trans (wordSubtractSchedule_eval _ _ bit))

end RelativizedClasses
