import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.DeterminantSchedule

/-! # Exact coefficient readout from the affine resultant schedule -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial Matrix

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem radixWord_zero {q parameters : ℕ} (base : ℕ) :
    radixWordPolynomial (q := q) base (0 : MvPolynomial (Fin parameters) ℤ) = 0 := by
  simp only [radixWordPolynomial, map_zero, Polynomial.map_zero]

private theorem radixWord_one {q parameters : ℕ} (base : ℕ) :
    radixWordPolynomial (q := q) base (1 : MvPolynomial (Fin parameters) ℤ) = 1 := by
  simp only [radixWordPolynomial, map_one, Polynomial.map_one]

/-- The circuit uses the coefficient bank of the equations and the linear form. -/
noncomputable def resultantDeterminantInputs {q n parameters : ℕ}
    (base parameterBase d count width : ℕ)
    (f : Fin n → MvPolynomial (Fin n) (MvPolynomial (Fin parameters) ℤ))
    (u : Option (Fin n) → MvPolynomial (Fin parameters) ℤ) :
    Fin (resultantDeterminantSchedule q n base d count width).literalCount → Bool :=
  fun wire => resultantCoefficientBits (q := q) base parameterBase f u wire.val

private theorem resultantDeterminantRoute_pack {q n parameters base : ℕ}
    (hb : 1 < base) (hN : base ^ n ≤ 2 ^ q) (parameterBase d count width : ℕ)
    (f : Fin n → MvPolynomial (Fin n) (MvPolynomial (Fin parameters) ℤ))
    (u : Option (Fin n) → MvPolynomial (Fin parameters) ℤ) :
    let A := paddedAffineResultantMatrix base f d u
    let input := resultantDeterminantInputs (q := q) base parameterBase d count width f u
    let source := bitSource ((n + 1) * base ^ n * (2 ^ q * 2 ^ q))
    (fun wire : Fin (polynomialDeterminantSchedule q (base ^ n) count width).literalCount =>
      (resultantDeterminantRoute q n base d wire.val).eval (source.contents input source.depth)) =
      polynomialMatrixGridInputs (radixMatrixWord hN parameterBase A) := by
  intro A input source
  funext wire
  let G := integerPolynomialGrid q
  let N := 2 ^ q
  let W := N * N
  obtain ⟨cell, bit, hwire⟩ := exists_block_address
    (show Fin ((N * N) * G.width) from wire)
  obtain ⟨row, col, hcell⟩ := exists_block_address cell
  let operand (cell : Fin (N * N)) := polynomialPrefixBits
    (radixMatrixWord hN parameterBase A
      ⟨cell.val / N, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr cell.isLt⟩
      ⟨cell.val % N, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
  have hdiv : wire.val / G.width = cell.val := by
    rw [hwire, block_address_div cell bit]
  have hmod : wire.val % G.width = bit.val := by
    rw [hwire, block_address_mod cell bit]
  have hr : cell.val / N = row.val := by rw [hcell, block_address_div row col]
  have hc : cell.val % N = col.val := by rw [hcell, block_address_mod row col]
  change (resultantDeterminantRoute q n base d wire.val).eval _ = G.packBlocks operand wire
  unfold resultantDeterminantRoute LayerSchedule.packBlocks
  change
    (if wire.val % G.width < W then
      if wire.val / G.width / N < base ^ n ∧ wire.val / G.width % N < base ^ n then
        resultantEntryGate n base d W (wire.val / G.width / N) (wire.val / G.width % N)
          (wire.val % G.width)
      else .constant (decide (wire.val / G.width / N = wire.val / G.width % N ∧
        wire.val % G.width = 0))
    else .constant false).eval (source.contents input source.depth) = _
  simp only [hdiv, hmod, hr, hc]
  by_cases hbit : bit.val < W
  · let e : Fin W := ⟨bit.val, hbit⟩
    have hG : bit.val < G.literalCount := hbit
    rw [ite_eq_left hbit, dite_eq_left hG]
    change _ = operand cell e
    have hRead : ∀ k < (n + 1) * base ^ n * W,
        source.contents input source.depth k = resultantCoefficientBits (q := q) base parameterBase
          f u k := by
      intro k hk
      exact bitSource_contents input (⟨k, hk⟩ : Fin ((n + 1) * base ^ n * W))
    have hrCast : (⟨cell.val / N,
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr cell.isLt⟩ : Fin N) = row := Fin.ext hr
    have hcCast : (⟨cell.val % N, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin N) = col := Fin.ext hc
    unfold operand
    rw [hrCast, hcCast]
    by_cases hr' : row.val < base ^ n
    · by_cases hc' : col.val < base ^ n
      · rw [ite_eq_left (And.intro hr' hc')]
        have hEntry := resultantEntryGate_congr (d := d)
          (⟨row.val, hr'⟩ : Fin (base ^ n)) ⟨col.val, hc'⟩ e _ _ hRead
        rw [hEntry]
        rw [radixMatrixWord, Matrix.map_apply, PolynomialSystems.MatrixPadding.identityPad,
          dite_eq_left hr', dite_eq_left hc']
        exact resultantEntryGate_eval hb parameterBase d f u ⟨row.val, hr'⟩ ⟨col.val, hc'⟩ e
      · have hnEq : row.val ≠ col.val := fun h => hc' (h ▸ hr')
        rw [ite_eq_right (fun h => hc' h.2), AddressedGate.eval]
        rw [radixMatrixWord, Matrix.map_apply, PolynomialSystems.MatrixPadding.identityPad,
          dite_eq_left hr', dite_eq_right hc',
          radixWord_zero, polynomialPrefixBits_zero, decide_eq_false (fun h => hnEq h.1)]
    · have hNo : ¬ (row.val < base ^ n ∧ col.val < base ^ n) := fun h => hr' h.1
      rw [ite_eq_right hNo, AddressedGate.eval]
      rw [radixMatrixWord, Matrix.map_apply, PolynomialSystems.MatrixPadding.identityPad,
        dite_eq_right hr']
      by_cases hc' : col.val < base ^ n
      · have hnEq : row.val ≠ col.val := fun h => hr' (h.symm ▸ hc')
        rw [ite_eq_left hc', radixWord_zero, polynomialPrefixBits_zero,
          decide_eq_false (fun h => hnEq h.1)]
      · rw [ite_eq_right hc']
        by_cases hEq : row = col
        · have hv := congrArg Fin.val hEq
          rw [ite_eq_left hEq, radixWord_one, polynomialPrefixBits_one]
          change decide (row.val = col.val ∧ bit.val = 0) = decide (bit.val = 0)
          simp [hv]
        · rw [ite_eq_right hEq, radixWord_zero, polynomialPrefixBits_zero,
            decide_eq_false (fun h => hEq (Fin.ext h.1))]
  · have hG : ¬ bit.val < G.literalCount := hbit
    rw [ite_eq_right hbit, dite_eq_right hG, AddressedGate.eval]

/-- Read an exact coefficient of the symbolic affine resultant modulo the word base. -/
theorem resultantDeterminantSchedule_coeff {q n parameters base sampleBits : ℕ}
    (hq : 0 < q) (hb : 1 < base) (parameterBase d : ℕ)
    (hOrder : base ^ n + 1 ≤ 2 ^ q) (hD : affineResultantDegree n d < base)
    (hParameterBase : 1 < parameterBase) (hc : parameterBase ^ parameters + 1 ≤ 2 ^ q)
    (f : Fin n → MvPolynomial (Fin n) (MvPolynomial (Fin parameters) ℤ))
    (u : Option (Fin n) → MvPolynomial (Fin parameters) ℤ)
    (hA : ∀ i j, (paddedAffineResultantMatrix base f d u i j).totalDegree < parameterBase)
    (hd : (affineResultant f d u).totalDegree < parameterBase)
    (hSample : ∀ i : Fin (parameterBase ^ parameters),
      |(radixMatrixSample parameterBase (paddedAffineResultantMatrix base f d u) (i.val : ℤ)).det| ≤
        2 ^ sampleBits)
    (hw : fixedScaleDivisionCapacity (integerGridDeterminantWidth (parameterBase ^ parameters)
      sampleBits + 1)
      (integerGridDeterminantWidth (parameterBase ^ parameters) sampleBits) < 2 ^ q)
    (e : Fin parameters →₀ ℕ) (he : ∀ i, e i < parameterBase) (bit : Fin (2 ^ q)) :
    let count := parameterBase ^ parameters
    let width := integerGridDeterminantWidth count sampleBits
    let C := resultantDeterminantSchedule q n base d count width
    C.contents (resultantDeterminantInputs base parameterBase d count width f u) C.depth
      (radixExponent parameterBase e * (parallelDivisionSchedule q width).width + bit.val) =
      modularBit ((affineResultant f d u).coeff e : Word q) bit := by
  intro count width C
  let A := paddedAffineResultantMatrix base f d u
  have hDet : A.det = affineResultant f d u := paddedAffineResultantMatrix_det hb f d hD u
  have hDegree : A.det.totalDegree < parameterBase := hDet.symm ▸ hd
  dsimp only [C, resultantDeterminantSchedule]
  rw [LayerSchedule.routeInto_contents, resultantDeterminantRoute_pack hb
    ((Nat.le_succ _).trans hOrder) parameterBase d count width f u]
  rw [← hDet]
  exact polynomialDeterminantSchedule_coeff hq hOrder parameterBase hParameterBase hc A
    hA hDegree hSample hw e he bit

end RelativizedClasses
