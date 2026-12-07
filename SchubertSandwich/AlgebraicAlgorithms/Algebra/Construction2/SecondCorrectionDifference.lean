import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.CorrectionDifferences

/-! # The second correction difference and the first comparison bit -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private def secondDifferenceGate (q wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q then .copy wire else .copy ((wordSubtractSchedule q).width + wire)

private def secondDifferenceRetainGate (q wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q then .copy ((wordSubtractSchedule q).width + wire) else .copy (2 ^ q - 1)

/-- Subtract the divisor once more and retain the first difference's top bit. -/
abbrev secondDifferenceFrame (q : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let T := wordSubtractSchedule q
  (firstDifferenceFrame q).routeInto (T.carryAlong (n + 1))
    (T.carryRoute (secondDifferenceGate q) (secondDifferenceRetainGate q))

/-- The second comparison uses the residue of a−guess⋅b−b, while the retained
top bit is from a−guess⋅b. -/
theorem secondDifferenceFrame_contents {q : ℕ} (guess a b : Word q) :
    let S := secondDifferenceFrame q
    let T := wordSubtractSchedule q
    let n := 2 ^ q
    let args := correctionInputs guess a b
    let j : Fin n := ⟨n - 1, Nat.sub_lt (Nat.two_pow_pos q) (by decide)⟩
    (∀ i : Fin n, S.contents args S.depth i.val = modularBit (a - guess * b - b) i) ∧
    (∀ i : Fin n, S.contents args S.depth (T.width + i.val) = modularBit guess i) ∧
    S.contents args S.depth (T.width + n) = modularBit (a - guess * b) j := by
  let n := 2 ^ q
  let T := wordSubtractSchedule q
  let B := firstDifferenceFrame q
  let S := secondDifferenceFrame q
  let args := correctionInputs guess a b
  let difference := a - guess * b
  let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.two_pow_pos q) (by decide)⟩
  let keep : Fin (n + 1) → Bool := fun i =>
    if hi : i.val < n then modularBit guess ⟨i.val, hi⟩ else modularBit difference last
  obtain ⟨hdiff, hret⟩ := firstDifferenceFrame_contents guess a b
  have h := B.routeCarryAlong_contents T (n + 1) (secondDifferenceGate q)
    (secondDifferenceRetainGate q) args
  have hc : (fun i : Fin T.literalCount => (secondDifferenceGate q i.val).eval
      (B.contents args B.depth)) = carryInputs (modularBit difference) (modularBit b) := by
    funext i
    have hi : i.val < 2 * n := i.isLt
    by_cases hlo : i.val < n
    · rw [secondDifferenceGate, ite_eq_left hlo, AddressedGate.eval, hdiff ⟨i.val, hlo⟩]
      simp only [carryInputs, dite_eq_left (show i.val < 2 ^ q from hlo)]
      rfl
    · rw [secondDifferenceGate, ite_eq_right hlo, AddressedGate.eval, hret ⟨i.val, hi⟩]
      simp only [carryInputs, dite_eq_right (show ¬i.val < 2 ^ q from hlo)]
  have hr : (fun i : Fin (n + 1) => (secondDifferenceRetainGate q i.val).eval
      (B.contents args B.depth)) = keep := by
    funext i
    by_cases hi : i.val < n
    · rw [secondDifferenceRetainGate, ite_eq_left hi, AddressedGate.eval]
      have hb : i.val < 2 * n := by omega
      rw [hret ⟨i.val, hb⟩]
      rw [carryInputs, dite_eq_left (show i.val < 2 ^ q from hi)]
      unfold keep
      rw [dite_eq_left hi]
    · rw [secondDifferenceRetainGate, ite_eq_right hi, AddressedGate.eval, hdiff last]
      simp only [keep, dite_eq_right hi]
      rfl
  rw [hc, hr] at h
  change (∀ i : Fin n, S.contents args S.depth i.val = _) ∧
    (∀ i : Fin n, S.contents args S.depth (T.width + i.val) = _) ∧
    S.contents args S.depth (T.width + n) = _
  rw [h]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [T.carryAlong_core _ _ (i.isLt.trans_le T.resultCount_le), ← T.eval_eq_contents _ i]
    exact wordSubtractSchedule_eval _ _ i
  · intro i
    rw [T.carryAlong_retained _ keep le_rfl ⟨i.val, i.isLt.trans (Nat.lt_succ_self _)⟩]
    simp only [keep, dite_eq_left i.isLt]
    rfl
  · rw [T.carryAlong_retained _ keep le_rfl ⟨n, Nat.lt_succ_self _⟩]
    simp [keep, difference, last]
    rfl

end RelativizedClasses
