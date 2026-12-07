import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.Frames

/-! # Read each component in the packed sampling output -/

namespace RelativizedClasses

open scoped Polynomial
private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The final gather exposes the parameter, its processed copy, and the computed test rows. -/
theorem samplingTestBank_components {source : LayerSchedule} {q n count base degree m : ℕ}
    {atom : ℕ → ℕ → ℕ → AddressedGate} {coord : ℕ → ℕ → AddressedGate}
    {parameter : ℕ → AddressedGate} (input : Fin source.literalCount → Bool) (hm : m ≤ 2 ^ q)
    (coefficients : ℕ → ℕ → (Word q)[X]) (coordinates : ℕ → (Word q)[X])
    (p : Fin (2 ^ q * 2 ^ q) → Bool)
    (ha : ∀ (row term : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)),
      (atom row.val term.val bit.val).eval (source.contents input source.depth) =
        polynomialPrefixBits (coefficients row.val term.val) bit)
    (hc : ∀ (i : Fin (n + 1)) (bit : Fin (2 ^ q * 2 ^ q)),
      (coord i.val bit.val).eval (source.contents input source.depth) =
        polynomialPrefixBits (coordinates i.val) bit)
    (hp : ∀ bit : Fin (2 ^ q * 2 ^ q), (parameter bit.val).eval (source.contents input source.depth)
      = p bit) :
    let W := 2 ^ q * 2 ^ q
    let C := chartSubstitutionSchedule q n base degree
    let D := chartHasseNumeratorSchedule q count base 1
    let S := samplingTestBank source q n count base degree m atom coord parameter
    (∀ bit : Fin W, S.contents input S.depth bit.val = p bit) ∧
    (∀ bit : Fin W, S.contents input S.depth (W + bit.val) = D.contents p D.depth bit.val) ∧
    (∀ bit : Fin W, S.contents input S.depth (2 * W + bit.val) = polynomialPrefixBits
      (coordinates 0) bit) ∧
    (∀ (i : Fin m) (bit : Fin W), S.contents input S.depth ((i.val + 3) * W + bit.val) =
      C.contents (chartSubstitutionInputs coefficients coordinates) C.depth
        (i.val * (densePolynomialSumBank q q).width + bit.val)) := by
  intro W C D S
  let F := samplingTestChartFrame source q n base degree atom coord parameter
  let G := samplingTestDerivativeFrame F q count base C.width
  obtain ⟨hChart, hParameter, hDenom⟩ := samplingTestChartFrame_reads
    (source := source) (q := q) (n := n) (base := base) (degree := degree)
    (atom := atom) (coord := coord) (parameter := parameter) input coefficients coordinates
      p ha hc hp
  obtain ⟨hDerivative, hRetain⟩ := samplingTestDerivativeFrame_reads
    (frame := F) (q := q) (count := count) (base := base) (carried := C.width) input p hParameter
  have hGather (row : Fin (m + 3)) (bit : Fin W) :
      S.contents input S.depth (row.val * W + bit.val) = G.contents input G.depth
        (if row.val = 0 then D.width + (C.width + bit.val)
        else if row.val = 1 then bit.val
        else if row.val = 2 then D.width + (C.width + (W + bit.val))
        else D.width + ((row.val - 3) * (densePolynomialSumBank q q).width + bit.val)) :=
    samplingTestGather_contents (q := q) (c := C.width) (d := D.width) G input row bit
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro bit
    let j : Fin (C.width + 2 * W) := ⟨C.width + bit.val, by have h := bit.isLt; omega⟩
    have h : S.contents input S.depth bit.val = G.contents input G.depth (D.width + j.val) := by
      simpa only [Fin.val_mk, Nat.zero_mul, Nat.zero_add, ite_true, j] using hGather ⟨0,
        by omega⟩ bit
    exact h.trans ((hRetain j).trans (hParameter bit))
  · intro bit
    have h : S.contents input S.depth (W + bit.val) = G.contents input G.depth bit.val := by
      simpa only [Fin.val_mk, Nat.one_mul, one_ne_zero, ite_false, ite_true] using hGather ⟨1,
        by omega⟩ bit
    exact h.trans (hDerivative bit)
  · intro bit
    let j : Fin (C.width + 2 * W) := ⟨C.width + (W + bit.val), by have h := bit.isLt; omega⟩
    have h : S.contents input S.depth (2 * W + bit.val) = G.contents input G.depth (D.width
      + j.val) := by
      simpa only [Fin.val_mk, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        ite_false, ite_true, j] using hGather ⟨2, by omega⟩ bit
    exact h.trans ((hRetain j).trans (hDenom bit))
  · intro i bit
    let row : Fin (m + 3) := ⟨i.val + 3, Nat.add_lt_add_right i.isLt 3⟩
    let P := densePolynomialSumBank q q
    let r := i.castLE hm
    let b : Fin P.width := bit.castLE P.resultCount_le
    let j : Fin C.width := ⟨i.val * P.width + bit.val,
      (block_address_lt r b).trans_le (le_max_right _ _)⟩
    let keep := j.castLE (Nat.le_add_right C.width (2 * W))
    have h0 : row.val ≠ 0 := by change i.val + 3 ≠ 0; omega
    have h1 : row.val ≠ 1 := by change i.val + 3 ≠ 1; omega
    have h2 : row.val ≠ 2 := by change i.val + 3 ≠ 2; omega
    have hRow : row.val - 3 = i.val := Nat.add_sub_cancel _ _
    have h := hGather row bit
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, hRow] at h
    exact h.trans ((hRetain keep).trans (hChart j))

end RelativizedClasses
