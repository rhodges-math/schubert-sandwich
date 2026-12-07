import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.DivisionScaleSelection
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.FixedScaleDivision

/-! # One geometric divider arm and its selection bit -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Run the fixed-scale divider and retain the selector for that scale. -/
abbrev divisionScaleArm (q width j : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let T := fixedScaleDivisionSchedule q (j + 1) width
  (divisionScalePreparationFrame q j).routeInto (T.carryAlong 1)
    (T.carryRoute AddressedGate.copy (fun _ => .conj (2 * n) (2 * n + 1)))

/-- The retained bit is one precisely for the highest set bit of the divisor. -/
theorem divisionScaleArm_contents {q width : ℕ} (j : Fin (2 ^ q)) (a b : Word q) :
    let S := divisionScaleArm q width j.val
    let T := fixedScaleDivisionSchedule q (j.val + 1) width
    let args := carryInputs (modularBit a) (modularBit b)
    (∀ i : Fin (2 ^ q), S.contents args S.depth i.val = T.circuit.eval args i) ∧
      S.contents args S.depth T.width = highestSetBit (modularBit b) j := by
  let n := 2 ^ q
  let S := divisionScaleArm q width j.val
  let T := fixedScaleDivisionSchedule q (j.val + 1) width
  let B := divisionScalePreparationFrame q j.val
  let args := carryInputs (modularBit a) (modularBit b)
  obtain ⟨hwords, hbit, hhigh⟩ := divisionScalePreparationFrame_contents j a b
  have h := B.routeCarryAlong_contents T 1 AddressedGate.copy (fun _ => .conj (2 * n)
    (2 * n + 1)) args
  have hcore : (fun i : Fin T.literalCount => (AddressedGate.copy i.val).eval
      (B.contents args B.depth)) = args := funext hwords
  have hkeep : (fun _ : Fin 1 => (AddressedGate.conj (2 * n) (2 * n + 1)).eval
      (B.contents args B.depth)) = fun _ => highestSetBit (modularBit b) j := by
    funext i
    rw [AddressedGate.eval, hbit, hhigh]
    rfl
  rw [hcore, hkeep] at h
  change (∀ i : Fin n, S.contents args S.depth i.val = _) ∧ S.contents args S.depth T.width = _
  rw [h]
  constructor
  · intro i
    rw [T.carryAlong_core _ _ (i.isLt.trans_le T.resultCount_le), ← T.eval_eq_contents _ i]
  · exact T.carryAlong_retained _ _ le_rfl (0 : Fin 1)

/-- The leading divisor bit and the stage width identify the unique arm that
computes the quotient. -/
theorem divisionScaleArm_active {q width : ℕ}
    (hwidth : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (a b : ℤ) (hb : 0 < b) (hbwidth : b.natAbs ≤ 2 ^ width)
    (ha : |(a : ℝ)| ≤ (2 : ℝ) ^ width) (j i : Fin (2 ^ q)) :
    let T := fixedScaleDivisionSchedule q (j.val + 1) width
    let S := divisionScaleArm q width j.val
    let args := carryInputs (modularBit (a : Word q)) (modularBit (b : Word q))
    (S.contents args S.depth T.width && S.contents args S.depth i.val) =
      (decide (j.val = b.natAbs.log2) && modularBit ((a / b : ℤ) : Word q) i) := by
  let n := 2 ^ q
  let T := fixedScaleDivisionSchedule q (j.val + 1) width
  let S := divisionScaleArm q width j.val
  let args := carryInputs (modularBit (a : Word q)) (modularBit (b : Word q))
  change (S.contents args S.depth T.width && S.contents args S.depth i.val) = _
  obtain ⟨hc, hkeep⟩ := divisionScaleArm_contents (width := width) j (a : Word q) (b : Word q)
  have hw : width < n := by unfold fixedScaleDivisionCapacity at hwidth; omega
  have hscale := geometricDivisionScale_le b hb width hbwidth
  have htop : b.natAbs.log2 < n := by unfold geometricDivisionScale at hscale; omega
  have hbcap : b.natAbs < 2 ^ n := hbwidth.trans_lt (Nat.pow_lt_pow_right (by decide) hw)
  rw [hkeep, highestSetBit_eq_decide b hb hbcap htop j]
  by_cases h : j.val = b.natAbs.log2
  · have hsame : j.val + 1 = geometricDivisionScale b := by rw [h]; rfl
    obtain ⟨h₀, h₁⟩ := geometricDivisionScale_spec b hb
    rw [← hsame] at h₀ h₁
    have ht : fixedScaleDivisionCapacity (j.val + 1) width < n := by
      apply lt_of_le_of_lt _ hwidth
      unfold fixedScaleDivisionCapacity
      dsimp only [geometricDivisionScale] at hscale
      exact Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega : j.val + 1 ≤ width + 1)) _) _
    rw [hc i, fixedScaleDivisionSchedule_eval ht a b hb h₀ h₁.le ha i]
  · simp only [h, decide_false, Bool.false_and]

end RelativizedClasses
