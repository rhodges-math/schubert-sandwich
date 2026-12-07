import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.CorrectionBounds
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordCapacity

/-! # The signed power-of-two floor of the finite reciprocal -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The guess and original operands occupy three consecutive word slots. -/
abbrev divisionGuessFrame (q scale terms : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let T := bitSource n
  (divisionNumeratorFrame q scale terms).routeInto (T.carryAlong (2 * n))
    (T.carryRoute (signedRightShiftGate 0 n (scale * terms))
      (fun i => .copy ((productSchedule q).width + i)))

/-- The routed floor and retained operands are exact when the numerator fits. -/
theorem divisionGuessFrame_contents {q scale terms : ℕ} (ht : terms ≤ 2 ^ q) (a b : ℤ)
    (hfit : signedWordFits (2 ^ q) (geometricQuotientNumerator a b scale terms)) :
    let S := divisionGuessFrame q scale terms
    let args := carryInputs (modularBit (a : Word q)) (modularBit (b : Word q))
    (∀ i : Fin (2 ^ q), S.contents args S.depth i.val =
      modularBit (geometricQuotientGuess a b scale terms : Word q) i) ∧
    ∀ i : Fin (2 * 2 ^ q), S.contents args S.depth (2 ^ q + i.val) = args i := by
  let n := 2 ^ q
  let T := bitSource n
  let S := divisionGuessFrame q scale terms
  let B := divisionNumeratorFrame q scale terms
  let value := geometricQuotientNumerator a b scale terms
  let args := carryInputs (modularBit (a : Word q)) (modularBit (b : Word q))
  let G := geometricQuotientGuess a b scale terms
  obtain ⟨hN, hret⟩ := divisionNumeratorFrame_contents ht (a : Word q) (b : Word q)
  have h := B.routeCarryAlong_contents T (2 * n) (signedRightShiftGate 0 n (scale * terms))
    (fun i => .copy ((productSchedule q).width + i)) args
  have hc : (fun i : Fin n => (signedRightShiftGate 0 n (scale * terms) i.val).eval
      (B.contents args B.depth)) = modularBit (G : Word q) := by
    funext i
    let j : Fin n := ⟨min (scale * terms + i.val) (n - 1), by have := Nat.two_pow_pos q; omega⟩
    change B.contents args B.depth (0 + j.val) = modularBit (G : Word q) i
    rw [Nat.zero_add, hN j, ← geometricQuotientNumerator_word a b scale terms]
    exact (modularBit_signedRightShift_width (Nat.two_pow_pos q) hfit (scale * terms) i).symm
  have hret' : (fun i : Fin (2 * n) => (AddressedGate.copy ((productSchedule q).width + i.val)).eval
      (B.contents args B.depth)) = args := funext hret
  rw [hc, hret'] at h
  change (∀ i : Fin n, S.contents args S.depth i.val = _) ∧ _
  rw [h]
  constructor
  · intro i
    rw [T.carryAlong_core _ _ i.isLt]
    change (if hi : i.val < n then modularBit (G : Word q) ⟨i.val, hi⟩ else false) = _
    rw [dite_eq_left i.isLt]
  · intro i
    exact T.carryAlong_retained _ _ le_rfl i

end RelativizedClasses
