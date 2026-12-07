import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.GramDeterminant
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.TruncatedPolynomialPower
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.DenseExponentFrame

/-! # Coefficient readout from the identity-padded stationarity Gram matrix -/

namespace RelativizedClasses

open PolynomialSystems Matrix

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem gramRadixPad_outside {q rows vars base : ℕ}
    (fit : rows ≤ 2 ^ q) (A : Matrix (Fin rows) (Fin rows) (MvPolynomial (Fin vars) ℤ))
    (i j : Fin (2 ^ q)) (hout : ¬ (i.val < rows ∧ j.val < rows)) :
    radixMatrixWord fit base A i j = if i = j then 1 else 0 := by
  rw [radixMatrixWord, Matrix.map_apply]
  by_cases he : i = j
  · subst j
    have hi : ¬ i.val < rows := fun h => hout ⟨h, h⟩
    rw [PolynomialSystems.MatrixPadding.identityPad, dite_eq_right hi, ite_eq_right hi,
      ite_eq_left rfl, ite_eq_left rfl]
    simp only [radixWordPolynomial, map_one, Polynomial.map_one]
  · have hPad : PolynomialSystems.MatrixPadding.identityPad fit A i j = 0 := by
      unfold PolynomialSystems.MatrixPadding.identityPad
      by_cases hi : i.val < rows
      · have hj : ¬ j.val < rows := fun h => hout ⟨hi, h⟩
        rw [dite_eq_left hi, dite_eq_right hj]
      · rw [dite_eq_right hi]
        by_cases hj : j.val < rows
        · rw [ite_eq_left hj]
        · rw [ite_eq_right hj, ite_eq_right he]
    rw [hPad, ite_eq_right he]
    simp only [radixWordPolynomial, map_zero, Polynomial.map_zero]

private theorem gradientGramGridGate_eval {q rows vars base : ℕ}
    (fit : rows ≤ 2 ^ q) (A : Matrix (Fin rows) (Fin rows) (MvPolynomial (Fin vars) ℤ))
    (read : ℕ → Bool)
    (hRead : ∀ (i j : Fin rows) (pos : Fin (2 ^ q * 2 ^ q)),
      read ((i.val * rows + j.val) * (2 ^ q * 2 ^ q) + pos.val) =
        polynomialPrefixBits (radixWordPolynomial base (A i j)) pos)
    (i j : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)) :
    (gradientGramGridGate q rows (i.val * 2 ^ q + j.val) bit.val).eval read =
      polynomialPrefixBits (radixMatrixWord fit base A i j) bit := by
  dsimp only [gradientGramGridGate]
  rw [block_address_div i j, block_address_mod i j, ite_eq_left bit.isLt]
  by_cases h : i.val < rows ∧ j.val < rows
  · rw [ite_eq_left h, AddressedGate.eval, radixMatrixWord, Matrix.map_apply,
      PolynomialSystems.MatrixPadding.identityPad, dite_eq_left h.1, dite_eq_left h.2]
    exact hRead ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ bit
  · rw [ite_eq_right h, AddressedGate.eval, gramRadixPad_outside fit A i j h]
    by_cases he : i = j
    · rw [ite_eq_left he, polynomialPrefixBits_one]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨congrArg Fin.val he, h⟩⟩
    · rw [ite_eq_right he, polynomialPrefixBits_zero,
        decide_eq_false (fun h => he (Fin.ext h.1))]

/-- Identity-padded grid bits agree with the determinant circuit's standard input format. -/
theorem gradientGramGrid_pack {q rows vars base : ℕ}
    (fit : rows ≤ 2 ^ q) (A : Matrix (Fin rows) (Fin rows) (MvPolynomial (Fin vars) ℤ))
    (read : ℕ → Bool)
    (hRead : ∀ (i j : Fin rows) (pos : Fin (2 ^ q * 2 ^ q)),
      read ((i.val * rows + j.val) * (2 ^ q * 2 ^ q) + pos.val) =
        polynomialPrefixBits (radixWordPolynomial base (A i j)) pos) :
    (fun wire : Fin (polynomialMatrixGrid q).literalCount =>
      (gradientGramGridRoute q rows wire.val).eval read) =
        polynomialMatrixGridInputs (radixMatrixWord fit base A) := by
  let G := integerPolynomialGrid q
  let N := 2 ^ q
  let P := N * N
  let matrix := radixMatrixWord fit base A
  let args (cell : Fin P) := polynomialPrefixBits (matrix
    ⟨cell.val / N, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr cell.isLt⟩
    ⟨cell.val % N, Nat.mod_lt _ (Nat.two_pow_pos q)⟩)
  funext wire
  obtain ⟨cell, localBit, hw⟩ := exists_block_address (show Fin (P * G.width) from wire)
  obtain ⟨i, j, hc⟩ := exists_block_address cell
  have hd : wire.val / G.width = cell.val := by rw [hw, block_address_div cell localBit]
  have hm : wire.val % G.width = localBit.val := by rw [hw, block_address_mod cell localBit]
  have hr : (⟨cell.val / N, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr cell.isLt⟩ :
      Fin N) = i := Fin.ext (show cell.val / N = i.val by rw [hc, block_address_div i j])
  have hj : (⟨cell.val % N, Nat.mod_lt _ (Nat.two_pow_pos q)⟩ : Fin N) = j :=
    Fin.ext (show cell.val % N = j.val by rw [hc, block_address_mod i j])
  change (gradientGramGridGate q rows (wire.val / G.width) (wire.val % G.width)).eval read =
    G.packBlocks args wire
  unfold LayerSchedule.packBlocks
  simp only [hd, hm]
  by_cases h : localBit.val < P
  · have h' : localBit.val < G.literalCount := h
    rw [dite_eq_left h']
    change (gradientGramGridGate q rows cell.val localBit.val).eval read =
      args cell (⟨localBit.val, h⟩ : Fin P)
    unfold args
    rw [hr, hj]
    rw [hc]
    exact gradientGramGridGate_eval fit A read hRead i j ⟨localBit.val, h⟩
  · have h' : ¬ localBit.val < G.literalCount := h
    rw [dite_eq_right h']
    unfold gradientGramGridGate
    rw [ite_eq_right h, AddressedGate.eval]

/-- The core grid outputs agree with the padded matrix evaluation even with a saved suffix. -/
theorem gradientGramDeterminant_core {source : LayerSchedule} {q rows vars base : ℕ}
    (fit : rows ≤ 2 ^ q) (A : Matrix (Fin rows) (Fin rows) (MvPolynomial (Fin vars) ℤ))
    (input : Fin source.literalCount → Bool) (count width sideBase extra : ℕ)
    (hRead : ∀ (i j : Fin rows) (pos : Fin (2 ^ q * 2 ^ q)),
      source.contents input source.depth ((i.val * rows + j.val) * (2 ^ q * 2 ^ q) + pos.val) =
        polynomialPrefixBits (radixWordPolynomial base (A i j)) pos)
    (wire : Fin (polynomialDeterminantSchedule q rows count width).width) :
    let S := gradientGramDeterminant source q rows count width sideBase extra
    let D := polynomialDeterminantSchedule q rows count width
    S.contents input S.depth wire.val =
      D.contents (polynomialMatrixGridInputs (radixMatrixWord fit base A)) D.depth wire.val := by
  intro S D
  let hold (i : ℕ) := AddressedGate.copy (sideBase + i)
  let route := D.carryRoute (gradientGramGridRoute q rows) hold
  have hPack := gradientGramGrid_pack fit A (source.contents input source.depth) hRead
  change (source.routeInto (D.carryAlong extra) route).contents input
    (source.routeInto (D.carryAlong extra) route).depth wire.val = _
  rw [LayerSchedule.routeCarryAlong_contents, hPack, LayerSchedule.carryAlong_core _ _ _ wire.isLt]

/-- A coefficient bit address stays within the determinant circuit register array. -/
theorem gradientGramDeterminant_address_lt {q rows count width : ℕ}
    (slot : Fin count) (bit : Fin (2 ^ q)) :
    slot.val * (parallelDivisionSchedule q width).width + bit.val <
      (polynomialDeterminantSchedule q rows count width).width := by
  let D := polynomialDeterminantSchedule q rows count width
  let E := parallelDivisionSchedule q width
  let pos : Fin E.width := bit.castLE E.resultCount_le
  exact (block_address_lt slot pos).trans_le D.resultCount_le

/-- A strided output word is the exact Gram determinant coefficient modulo the word base. -/
theorem gradientGramDeterminant_coeff {source : LayerSchedule} {q rows vars base sampleBits : ℕ}
    (hq : 0 < q) (hn : rows + 1 ≤ 2 ^ q) (hb : 1 < base) (hc : base ^ vars + 1 ≤ 2 ^ q)
    (A : Matrix (Fin rows) (Fin rows) (MvPolynomial (Fin vars) ℤ))
    (input : Fin source.literalCount → Bool) (sideBase extra : ℕ)
    (hRead : ∀ (i j : Fin rows) (pos : Fin (2 ^ q * 2 ^ q)),
      source.contents input source.depth ((i.val * rows + j.val) * (2 ^ q * 2 ^ q) + pos.val) =
        polynomialPrefixBits (radixWordPolynomial base (A i j)) pos)
    (hA : ∀ i j, (A i j).totalDegree < base) (hd : A.det.totalDegree < base)
    (hSample : ∀ i : Fin (base ^ vars), |(radixMatrixSample base A (i.val : ℤ)).det|
      ≤ 2 ^ sampleBits)
    (hw : fixedScaleDivisionCapacity (integerGridDeterminantWidth (base ^ vars) sampleBits + 1)
      (integerGridDeterminantWidth (base ^ vars) sampleBits) < 2 ^ q)
    (e : Fin vars →₀ ℕ) (he : ∀ i, e i < base) (bit : Fin (2 ^ q)) :
    let count := base ^ vars
    let width := integerGridDeterminantWidth count sampleBits
    let S := gradientGramDeterminant source q rows count width sideBase extra
    S.contents input S.depth (radixExponent base e * (parallelDivisionSchedule q width).width +
      bit.val) = modularBit (A.det.coeff e : Word q) bit := by
  intro count width S
  let D := polynomialDeterminantSchedule q rows count width
  let slot : Fin count := ⟨radixExponent base e, radixExponent_lt hb e he⟩
  let addr : Fin D.width := ⟨slot.val * (parallelDivisionSchedule q width).width + bit.val,
    gradientGramDeterminant_address_lt (rows := rows) (width := width) slot bit⟩
  change S.contents input S.depth addr.val = _
  refine (gradientGramDeterminant_core ((Nat.le_succ rows).trans hn) A input
    count width sideBase extra hRead addr).trans ?_
  exact polynomialDeterminantSchedule_coeff hq hn base hb hc A hA hd hSample hw e he bit

end RelativizedClasses
