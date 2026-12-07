import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ParallelDivision

/-! # Width and depth of the signed parallel divider -/

namespace RelativizedClasses

/-- The divider has depth cubic in the binary address length of a word. -/
theorem parallelDivisionSchedule_depth (q width : ℕ) :
    (parallelDivisionSchedule q width).depth = 59 + q * (39 + q * (15 + 2 * q)) := by
  let A := (carryAdderSchedule q).depth
  let P := (productSchedule q).depth
  let G := (geometricWordSumSchedule q 1 (width + 1)).depth
  have hG : G = 3 + q * (P + 1) + q * (A + 1) := by
    change (0 + (1 + (1 + q * (P + 1)))) + (1 + (0 + q * (A + 1))) = _
    ring
  change ((0 + (1 + ((0 + (1 + q)) + (1 + 0) + (1 +
      (((0 + (1 + ((0 + (1 + A)) + (1 + 0)))) + (1 + G) + (1 + P) + (1 + 0)) +
        (1 + ((0 + (1 + P)) + (1 + ((0 + (1 + A)) + (1 + 0))) +
          (1 + ((0 + (1 + A)) + (1 + 0))) + (1 + 0) + (1 + A)))))))) + (1 + q) + (1 + 0)) = _
  rw [hG]
  dsimp only [A, P]
  ring

/-- The reserved register array has polynomial size in the word length. -/
theorem parallelDivisionSchedule_width_le (q width : ℕ) :
    (parallelDivisionSchedule q width).width ≤ 2 ^ (5 * q + 6) := by
  let n := 2 ^ q
  let A := (carryAdderSchedule q).width
  let M := n * A
  let W := n * (2 * M)
  have hn : 1 ≤ n := Nat.two_pow_pos q
  have hA : 2 * n ≤ A := (carryAdderSchedule q).literalCount_le
  have hM : A ≤ M := Nat.le_mul_of_pos_left _ hn
  have hW : 2 * M ≤ W := Nat.le_mul_of_pos_left _ hn
  have hMW : M ≤ W := (by omega : M ≤ 2 * M).trans hW
  have hAW := hM.trans hMW
  have hnW : 4 * n ≤ W := by
    rw [show 4 * n = 2 * (2 * n) by ring]
    exact (Nat.mul_le_mul_left 2 (hA.trans hM)).trans hW
  have hsub : (wordSubtractSchedule q).width = A := by
    change max (max (2 * n) A) n = A
    rw [max_eq_right hA, max_eq_left (by omega)]
  have hgeom : (geometricWordSumSchedule q 1 (width + 1)).width = W := by
    change max (max n W) M = W
    rw [max_eq_right (show n ≤ W by omega), max_eq_left hMW]
  have hguess : (divisionGuessFrame q 1 (width + 1)).width ≤ W + 2 * n := by
    change max (max (max (max (2 * n) ((wordSubtractSchedule q).width + 2 * n))
      ((geometricWordSumSchedule q 1 (width + 1)).width + 2 * n)) (M + 2 * n)) (n + 2 * n) ≤ _
    rw [hsub, hgeom]
    omega
  have hcorr : (correctionSchedule q).width ≤ M + 3 * n := by
    change max (max (max (max (max (3 * n) (M + 3 * n))
      ((wordSubtractSchedule q).width + 2 * n)) ((wordSubtractSchedule q).width + (n + 1)))
        (n + 2)) A ≤ _
    rw [hsub]
    omega
  have hfixed : (fixedScaleDivisionSchedule q 1 width).width ≤ W + 3 * n := by
    change max (divisionGuessFrame q 1 (width + 1)).width (correctionSchedule q).width ≤ _
    exact max_le (hguess.trans (by omega)) (hcorr.trans (by omega))
  have harm : (divisionScaleArm q width 0).width ≤ W + 4 * n := by
    change max (max (max (2 * n) (n + 2 * n)) (2 * n + 2))
      ((fixedScaleDivisionSchedule q 1 width).width + 1) ≤ _
    omega
  have hbound : (parallelDivisionSchedule q width).width ≤ n * (W + 4 * n) := by
    change max (max (max (2 * n) (n * (divisionScaleArm q width 0).width)) (n * n)) n ≤ _
    have hf : W + 4 * n ≤ n * (W + 4 * n) := Nat.le_mul_of_pos_left _ hn
    have hArm := Nat.mul_le_mul_left n harm
    have hSquare : n * n ≤ n * (W + 4 * n) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hvalue : n * (W + 4 * n) ≤ 4 * n ^ 3 * A := by
    calc
      _ ≤ n * (W + W) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hnW _)
      _ = _ := by dsimp only [W, M]; ring
  have hconst : 4 * n ^ 3 * A ≤ 2 ^ (5 * q + 6) := by
    refine (Nat.mul_le_mul_left _ (carryAdder_width_le q)).trans ?_
    dsimp only [n]
    change 2 ^ (2 : ℕ) * (2 ^ q) ^ 3 * 2 ^ (2 * q + 4) ≤ _
    rw [← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact hbound.trans (hvalue.trans hconst)

end RelativizedClasses
