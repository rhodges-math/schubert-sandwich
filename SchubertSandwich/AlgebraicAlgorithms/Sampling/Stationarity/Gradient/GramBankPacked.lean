import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.GramBank

/-! # Exact packing of the gradient and its transpose -/

namespace RelativizedClasses

open scoped Polynomial Matrix

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem gradientGramSquareLoad_eval {q rows cols : ℕ} (cell : ℕ → ℕ → ℕ)
    (A : Matrix (Fin rows) (Fin cols) (Word q)[X]) (read : ℕ → Bool)
    (hRead : ∀ (i : Fin rows) (j : Fin cols) (pos : Fin (stationarityGradientPrefix q)),
      read (cell i.val j.val * stationarityGradientPrefix q + pos.val) =
        polynomialPrefixBits (A i j) pos)
    (wire : Fin (stationarityGradientPrefix q * stationarityGradientPrefix q)) :
    (gradientGramSquareLoad q rows cols cell wire.val).eval read =
      paddedPolynomialMatrixBits A wire := by
  let p := stationarityGradientPrefix q
  let r := wire.val / p / 2 ^ q
  let c := wire.val / p % 2 ^ q
  let i := wire.val % p
  change (if r < rows ∧ c < cols then AddressedGate.copy (cell r c * p + i)
    else .constant false).eval read =
      if hr : r < rows then if hc : c < cols then polynomialPrefixBits (A ⟨r, hr⟩ ⟨c, hc⟩)
        ⟨i, Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos q) (Nat.two_pow_pos q))⟩ else false
      else false
  by_cases hr : r < rows
  · by_cases hc : c < cols
    · rw [ite_eq_left ⟨hr, hc⟩, dite_eq_left hr, dite_eq_left hc, AddressedGate.eval]
      exact hRead ⟨r, hr⟩ ⟨c, hc⟩
        ⟨i, Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos q) (Nat.two_pow_pos q))⟩
    · have h : ¬ (r < rows ∧ c < cols) := fun he => hc he.2
      rw [ite_eq_right h, dite_eq_left hr, dite_eq_right hc, AddressedGate.eval]
  · have h : ¬ (r < rows ∧ c < cols) := fun he => hr he.1
    rw [ite_eq_right h, dite_eq_right hr, AddressedGate.eval]

private theorem gradientGramProductLoad_pack {source : LayerSchedule} {q rows cols : ℕ}
    (input : Fin source.literalCount → Bool) (A : Matrix (Fin rows) (Fin cols) ℤ[X])
    (hRead : ∀ (i : Fin rows) (j : Fin cols) (pos : Fin (stationarityGradientPrefix q)),
      source.contents input source.depth ((i.val * cols + j.val) * stationarityGradientPrefix q +
        pos.val) = polynomialPrefixBits ((A i j).map (Int.castRingHom (Word q))) pos) :
    (fun wire : Fin (polynomialMatrixProductSchedule q rows cols rows).literalCount =>
      (gradientGramProductLoad q rows cols wire.val).eval (source.contents input source.depth)) =
      polynomialMatrixProductBits (reducePolynomialMatrix q A) (reducePolynomialMatrix q
        A.transpose) := by
  let p := stationarityGradientPrefix q
  let B := reducePolynomialMatrix q A
  let T := reducePolynomialMatrix q A.transpose
  let read := source.contents input source.depth
  funext wire
  unfold gradientGramProductLoad polynomialMatrixProductBits carryInputs
  by_cases hl : wire.val < p * p
  · rw [ite_eq_left hl, dite_eq_left hl]
    exact gradientGramSquareLoad_eval (fun i j => i * cols + j) B read hRead ⟨wire.val, hl⟩
  · have hw : wire.val < 2 * (p * p) := wire.isLt
    have hh : wire.val - p * p < p * p := by omega
    rw [ite_eq_right hl, dite_eq_right hl]
    exact gradientGramSquareLoad_eval (fun i j => j * cols + i) T read
      (fun i j pos => hRead j i pos) ⟨wire.val - p * p, hh⟩

/-- The strided raw product prefix is the reduction of the exact integer Gram entry. -/
theorem gradientGramProduct_prefix {source : LayerSchedule} {q rows cols : ℕ}
    (input : Fin source.literalCount → Bool) (A : Matrix (Fin rows) (Fin cols) ℤ[X])
    (hRead : ∀ (i : Fin rows) (j : Fin cols) (pos : Fin (stationarityGradientPrefix q)),
      source.contents input source.depth ((i.val * cols + j.val) * stationarityGradientPrefix q +
        pos.val) = polynomialPrefixBits ((A i j).map (Int.castRingHom (Word q))) pos)
    (hq : 0 < q) (hshape : rows * rows ≤ 2 ^ q) (hcols : cols ≤ 2 ^ q)
    (i j : Fin rows) (pos : Fin (stationarityGradientPrefix q)) :
    let bank := gradientGramProduct source q rows cols
    bank.contents input bank.depth ((i.val * rows + j.val) *
      (densePolynomialSumBank q q).width + pos.val) =
      polynomialPrefixBits (((A * A.transpose) i j).map (Int.castRingHom (Word q))) pos := by
  intro bank
  obtain ⟨degree, bit, he⟩ := exists_block_address pos
  rw [show pos = polynomialPrefixAddress degree bit from Fin.ext he, polynomialPrefixBits_at,
    Polynomial.coeff_map]
  change (source.routeInto (polynomialMatrixProductSchedule q rows cols rows)
    (gradientGramProductLoad q rows cols)).contents input bank.depth _ = _
  rw [LayerSchedule.routeInto_contents, gradientGramProductLoad_pack input A hRead]
  exact polynomialMatrixProduct_intCoeff A A.transpose hq hshape hcols i j degree bit

end RelativizedClasses
