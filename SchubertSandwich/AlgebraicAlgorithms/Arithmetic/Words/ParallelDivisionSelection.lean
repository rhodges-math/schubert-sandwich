import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ParallelDivisionBank

/-! # Select the quotient bits given by the unique active arm -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Select a quotient bit only when its arm sets the leading-bit flag. -/
def divisionSelectionGate (q width wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let j := wire % n
  let i := wire / n
  let offset := j * (divisionArmWidth q width)
  .conj (offset + (divisionArmSelectorIndex q width)) (offset + i)

/-- Exactly one enabled arm supplies each quotient bit. -/
theorem divisionSelectionGate_eval {q width : ℕ}
    (hwidth : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (a b : ℤ) (hb : 0 < b) (hbwidth : b.natAbs ≤ 2 ^ width) (ha : |(a : ℝ)| ≤ (2 : ℝ) ^ width)
    (i j : Fin (2 ^ q)) :
    let B := divisionArmBank q width
    let args := carryInputs (modularBit (a : Word q)) (modularBit (b : Word q))
    (divisionSelectionGate q width (i.val * 2 ^ q + j.val)).eval (B.contents args B.depth) =
      (decide (j.val = b.natAbs.log2) && modularBit ((a / b : ℤ) : Word q) i) := by
  let n := 2 ^ q
  let F := divisionArmSelectorIndex q width
  let W := divisionArmWidth q width
  let B := divisionArmBank q width
  let args := carryInputs (modularBit (a : Word q)) (modularBit (b : Word q))
  dsimp only
  change (divisionSelectionGate q width (i.val * n + j.val)).eval (B.contents args B.depth) = _
  have hgate : divisionSelectionGate q width (i.val * n + j.val) =
      .conj (j.val * W + F) (j.val * W + i.val) := by
    change AddressedGate.conj ((i.val * n + j.val) % n * W + F)
      ((i.val * n + j.val) % n * W + (i.val * n + j.val) / n) = _
    rw [block_address_mod i j, block_address_div i j]
  rw [hgate, AddressedGate.eval]
  let k : Fin W := ⟨F, divisionArmSelectorIndex_lt q width⟩
  let l : Fin W := ⟨i.val, i.isLt.trans_le (divisionArmResultCount_le q width)⟩
  change (B.contents args B.depth (j.val * W + k.val) &&
    B.contents args B.depth (j.val * W + l.val)) = _
  rw [divisionArmBank_contents args j k, divisionArmBank_contents args j l]
  exact divisionScaleArm_active hwidth a b hb hbwidth ha j i

end RelativizedClasses
