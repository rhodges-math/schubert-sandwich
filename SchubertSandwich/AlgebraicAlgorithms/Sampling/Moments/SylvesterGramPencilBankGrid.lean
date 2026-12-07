import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.SylvesterGramPencilBankRead
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.DeterminantCircuit

/-! # Route the pencil bank to the identity-padded determinant grid -/

namespace RelativizedClasses

open PolynomialSystems Matrix

private theorem identityPad_outside {R : Type*} [CommRing R] {n N : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (fit : n ≤ N) (i j : Fin N)
    (hout : ¬ (i.val < n ∧ j.val < n)) :
    PolynomialSystems.MatrixPadding.identityPad fit A i j = if i = j then 1 else 0 := by
  by_cases he : i = j
  · subst j
    have hi : ¬ i.val < n := fun hi => hout ⟨hi, hi⟩
    simp [PolynomialSystems.MatrixPadding.identityPad, hi]
  · by_cases hi : i.val < n
    · have hj : ¬ j.val < n := fun hj => hout ⟨hi, hj⟩
      simp [PolynomialSystems.MatrixPadding.identityPad, hi, hj, he]
    · by_cases hj : j.val < n <;> simp [PolynomialSystems.MatrixPadding.identityPad, hi, hj, he]

/-- The grid input matches the standard padded radix matrix layout bit for bit. -/
theorem gramPencilGrid_pack {q b n base : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ)) (fit : n ≤ 2 ^ q)
    (bank : ℕ → Bool)
    (hRead : ∀ (i j : Fin n) (degree bit : Fin (2 ^ q)),
      bank ((i.val * n + j.val) * (densePolynomialLinearOp q true).width +
        (polynomialPrefixAddress degree bit).val) =
        polynomialPrefixBits (radixWordPolynomial base (A i j)) (polynomialPrefixAddress
          degree bit)) :
    (fun wire : Fin (polynomialMatrixGrid q).literalCount =>
      (gramPencilGridRoute q n wire.val).eval bank) =
    polynomialMatrixGridInputs (radixMatrixWord fit base A) := by
  funext wire
  let G := integerPolynomialGrid q
  let N := 2 ^ q
  let W := N * N
  obtain ⟨cell, localBit, hw⟩ := exists_block_address wire
  obtain ⟨i, j, hc⟩ := exists_block_address (show Fin W from cell)
  change cell.val = i.val * N + j.val at hc
  have hi : cell.val / N = i.val := by rw [hc, block_address_div i j]
  have hj : cell.val % N = j.val := by rw [hc, block_address_mod i j]
  have hi' : (⟨cell.val / N, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).2 cell.isLt⟩ :
      Fin N) = i := Fin.ext hi
  have hj' : (⟨cell.val % N, Nat.mod_lt _ (Nat.two_pow_pos q)⟩ : Fin N) = j :=
    Fin.ext hj
  rw [show wire = ⟨cell.val * G.width + localBit.val, block_address_lt cell localBit⟩ from
    Fin.ext hw]
  rw [gramPencilGridRoute_block, polynomialMatrixGridInputs, LayerSchedule.packBlocks_at]
  simp only [gramPencilGridGate]
  by_cases hb : localBit.val < W
  · rw [ite_eq_left hb]
    have hb' : localBit.val < G.literalCount := hb
    rw [dite_eq_left hb']
    rw [hi', hj', hi, hj]
    obtain ⟨degree, bit, hbit⟩ := exists_block_address (⟨localBit.val, hb⟩ : Fin W)
    change localBit.val = degree.val * N + bit.val at hbit
    have hpos : (⟨localBit.val, hb⟩ : Fin W) = polynomialPrefixAddress degree bit :=
      Fin.ext hbit
    change _ = polynomialPrefixBits (radixMatrixWord fit base A i j) ⟨localBit.val, hb⟩
    rw [hpos]
    by_cases hin : i.val < n ∧ j.val < n
    · rw [ite_eq_left hin, AddressedGate.eval]
      have huv : (radixMatrixWord fit base A) i j =
          radixWordPolynomial base (A ⟨i.val, hin.1⟩ ⟨j.val, hin.2⟩) := by
        simp [radixMatrixWord, PolynomialSystems.MatrixPadding.identityPad, hin.1, hin.2]
      rw [huv, hbit]
      exact hRead ⟨i.val, hin.1⟩ ⟨j.val, hin.2⟩ degree bit
    · rw [ite_eq_right hin, AddressedGate.eval]
      have he : (radixMatrixWord fit base A) i j = if i = j then 1 else 0 := by
        simp only [radixMatrixWord, Matrix.map_apply, identityPad_outside A fit i j hin]
        split <;> simp [radixWordPolynomial]
      by_cases heq : i = j
      · simp only [Fin.ext_iff] at heq ⊢
        rw [he, ite_eq_left (Fin.ext heq), polynomialPrefixBits_one]
        simp only [polynomialPrefixAddress, hbit, heq, true_and, N]
        exact decide_eq_decide.mpr Iff.rfl
      · have hn : i.val ≠ j.val := fun h => heq (Fin.ext h)
        simp [he, heq, hn, polynomialPrefixBits_zero]
  · have hb' : ¬ localBit.val < G.literalCount := hb
    rw [ite_eq_right hb, dite_eq_right hb', AddressedGate.eval]

/-- Feed the matrix subtraction bank directly to the determinant and interpolation schedule. -/
abbrev gramPencilDeterminant (source : LayerSchedule) (q n base count width offset stride : ℕ) :
    LayerSchedule :=
  (gramPencilBank source q n base offset stride).routeInto
    (polynomialDeterminantSchedule q n count width) (gramPencilGridRoute q n)

/-- The composite has the same terminal readout as the determinant given with the pencil. -/
theorem gramPencilDeterminant_contents {q b n base : ℕ} {source : LayerSchedule}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ)) (hb : 0 < base)
    (fit : n * n ≤ 2 ^ q) (hn : n ≤ 2 ^ q) (input : Fin source.literalCount → Bool)
    (count width offset stride : ℕ)
    (hRead : ∀ (i j : Fin n) (degree bit : Fin (2 ^ q)),
      source.contents input source.depth
        (offset + ((i.val * n + j.val) * stride + (degree.val * 2 ^ q + bit.val))) =
          modularBit ((radixPolynomial base (A i j)).coeff degree.val :
            ZMod (2 ^ (2 ^ q))) bit) :
    let S := gramPencilDeterminant source q n base count width offset stride
    let T := polynomialDeterminantSchedule q n count width
    S.contents input S.depth =
      T.contents (polynomialMatrixGridInputs (radixMatrixWord hn base (flattenedCharPencil A)))
        T.depth := by
  intro S T
  have hPack := gramPencilGrid_pack (flattenedCharPencil A) (base := base) hn
    ((gramPencilBank source q n base offset stride).contents input
      (gramPencilBank source q n base offset stride).depth)
    (gramPencilBank_contents A hb fit input offset stride hRead)
  let B := gramPencilBank source q n base offset stride
  change (B.routeInto T (gramPencilGridRoute q n)).contents input
    (B.routeInto T (gramPencilGridRoute q n)).depth = _
  rw [LayerSchedule.routeInto_contents, hPack]

end RelativizedClasses
