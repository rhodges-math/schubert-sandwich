import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction2.SecondCorrectionDifference
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordCapacity

/-! # Signs of the correction comparison differences -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Store the guess, then whether the first difference is negative, then
whether the second difference is nonnegative. -/
def correctionFlagsInputs {q : ℕ} (guess : Word q) (neg₁ pos₂ : Bool) (i : Fin (2 ^ q + 2))
    : Bool :=
  if h : i.val < 2 ^ q then modularBit guess ⟨i.val, h⟩
  else if i.val = 2 ^ q then neg₁ else pos₂

private def correctionFlagsGate (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let width := (wordSubtractSchedule q).width
  if wire < n then .copy (width + wire)
  else if wire = n then .copy (width + n)
  else .neg (n - 1)

/-- A routing layer extracts the two signs and saves the guess. -/
abbrev correctionFlagsFrame (q : ℕ) : LayerSchedule :=
  (secondDifferenceFrame q).routeInto (bitSource (2 ^ q + 2)) (correctionFlagsGate q)

/-- A fitting integer difference has exactly the sign read from its word. -/
theorem correctionFlagsFrame_contents {q : ℕ} (guess a b : ℤ)
    (h₁ : signedWordFits (2 ^ q) (a - guess * b))
    (h₂ : signedWordFits (2 ^ q) (a - (guess + 1) * b)) (i : Fin (2 ^ q + 2)) :
    let S := correctionFlagsFrame q
    let args := correctionInputs (guess : Word q) (a : Word q) (b : Word q)
    S.contents args S.depth i.val =
      correctionFlagsInputs (guess : Word q) (decide (a < guess * b))
        (decide ((guess + 1) * b ≤ a)) i := by
  let n := 2 ^ q
  let S := correctionFlagsFrame q
  let args := correctionInputs (guess : Word q) (a : Word q) (b : Word q)
  let G : Word q := guess
  let A : Word q := a
  let B : Word q := b
  obtain ⟨hdiff, hg, hs⟩ := secondDifferenceFrame_contents G A B
  have hsign₁ : modularBit (A - G * B)
      ⟨n - 1, Nat.sub_lt (Nat.two_pow_pos q) (by decide)⟩ = decide (a < guess * b) := by
    have h := modularBit_sign_width (Nat.two_pow_pos q) h₁
    rw [Int.cast_sub, Int.cast_mul] at h
    simpa only [sub_neg] using h
  have hsign₂ : (!(modularBit (A - G * B - B)
      ⟨n - 1, Nat.sub_lt (Nat.two_pow_pos q) (by decide)⟩)) =
      decide ((guess + 1) * b ≤ a) := by
    have he : a - (guess + 1) * b = a - guess * b - b := by ring
    have h := modularBit_sign_width (Nat.two_pow_pos q) h₂
    rw [he, Int.cast_sub, Int.cast_sub,
      Int.cast_mul] at h
    rw [show modularBit (A - G * B - B)
      ⟨n - 1, Nat.sub_lt (Nat.two_pow_pos q) (by decide)⟩ =
        decide (a - guess * b - b < 0) from h, ← decide_not]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, ← he, not_lt, sub_nonneg]
  change S.contents args S.depth i.val = _
  rw [LayerSchedule.routeInto_contents, bitSource_contents]
  by_cases hi : i.val < n
  · rw [correctionFlagsGate, ite_eq_left hi, AddressedGate.eval, hg ⟨i.val, hi⟩,
      correctionFlagsInputs, dite_eq_left (show i.val < 2 ^ q from hi)]
  · rw [correctionFlagsGate, ite_eq_right hi, correctionFlagsInputs,
      dite_eq_right (show ¬i.val < 2 ^ q from hi)]
    by_cases he : i.val = n
    · rw [ite_eq_left he, ite_eq_left (show i.val = 2 ^ q from he), AddressedGate.eval, hs, hsign₁]
    · rw [ite_eq_right he, ite_eq_right (show ¬ i.val = 2 ^ q from he), AddressedGate.eval,
        hdiff ⟨n - 1, Nat.sub_lt (Nat.two_pow_pos q) (by decide)⟩, hsign₂]

end RelativizedClasses
