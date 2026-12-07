import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.OriginalGramLayout

/-! # The decoded matrix inputs agree with the row-prefix coefficients -/

namespace RelativizedClasses

open PolynomialSystems Polynomial Matrix

private abbrev W (q : ℕ) := 2 ^ q * 2 ^ q
private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

private theorem originalGramSquareGate_read {q vars base count m n : ℕ}
    {a b : SturmRowPrefixLayout} {read : ℕ → Bool} {p g : SymbolicSturmRow (Coeff vars)}
    (ha : a.Reads q base count read p) (hb : b.Reads q base count read g)
    (hm : m < count) (hn : n < count) (transpose : Bool) (wire : Fin (W q * W q)) :
    let A := p.numerator.sylvester g.numerator m n
    (originalGramSquareGate q m n a b transpose wire.val).eval read =
      paddedPolynomialMatrixBits ((if transpose then A.transpose else A).map (radixWordPolynomial
        base)) wire := by
  intro A
  let row := wire.val / W q / 2 ^ q
  let col := wire.val / W q % 2 ^ q
  let bit : Fin (W q) := ⟨wire.val % W q, Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _)
    (Nat.two_pow_pos _))⟩
  change (if row < m + n ∧ col < m + n then
    if transpose then originalGramEntryGate m n a b col row bit.val
    else originalGramEntryGate m n a b row col bit.val
    else AddressedGate.constant false).eval read =
      if hr : row < m + n then
        if hc : col < m + n then
          polynomialPrefixBits (((if transpose then A.transpose else A).map (radixWordPolynomial
            base))
            ⟨row, hr⟩ ⟨col, hc⟩) bit
        else false
      else false
  by_cases hr : row < m + n
  · by_cases hc : col < m + n
    · rw [ite_eq_left (And.intro hr hc), dite_eq_left hr, dite_eq_left hc]
      cases transpose
      · simp only [Bool.false_eq_true, ite_false, Matrix.map_apply]
        exact originalGramEntryGate_read ha hb hm hn ⟨row, hr⟩ ⟨col, hc⟩ bit
      · simp only [ite_true, Matrix.map_apply, Matrix.transpose_apply]
        exact originalGramEntryGate_read ha hb hm hn ⟨col, hc⟩ ⟨row, hr⟩ bit
    · rw [ite_eq_right (fun h => hc h.2), dite_eq_left hr, dite_eq_right hc, AddressedGate.eval]
  · rw [ite_eq_right (fun h => hr h.1), dite_eq_right hr, AddressedGate.eval]

/-- The complete two-square argument has the exact padded bits of the two Sylvester factors. -/
theorem originalGramInputGate_pack {q vars base count m n : ℕ}
    {a b : SturmRowPrefixLayout} {read : ℕ → Bool} {p g : SymbolicSturmRow (Coeff vars)}
    (ha : a.Reads q base count read p) (hb : b.Reads q base count read g) (hm : m < count)
      (hn : n < count) :
    (fun wire : Fin (polynomialMatrixProductSource q).literalCount =>
      (originalGramInputGate q m n a b wire.val).eval read) =
        gramRadixProductBits q base (p.numerator.sylvester g.numerator m n) := by
  funext wire
  let A := p.numerator.sylvester g.numerator m n
  let size := W q * W q
  change (if wire.val < size then originalGramSquareGate q m n a b true wire.val
      else originalGramSquareGate q m n a b false (wire.val - size)).eval read =
    carryInputs (paddedPolynomialMatrixBits (A.transpose.map (radixWordPolynomial base)))
      (paddedPolynomialMatrixBits (A.map (radixWordPolynomial base))) wire
  by_cases hi : wire.val < size
  · rw [ite_eq_left hi, carryInputs, dite_eq_left hi]
    exact originalGramSquareGate_read ha hb hm hn true ⟨wire.val, hi⟩
  · rw [ite_eq_right hi, carryInputs, dite_eq_right hi]
    have hw : wire.val < 2 * size := wire.isLt
    exact originalGramSquareGate_read ha hb hm hn false ⟨wire.val - size, by omega⟩

/-- One coefficient of the Gram determinant is read at its base and pencil digits. -/
theorem originalGramSchedule_coeff {S : LayerSchedule} {q vars base rowCount m n sampleBits : ℕ}
    {a b : SturmRowPrefixLayout} {p g : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base rowCount (S.contents input S.depth) p)
    (hb : b.Reads q base rowCount (S.contents input S.depth) g)
    (hm : m < rowCount) (hn : n < rowCount)
    (hq : 0 < q) (hFit : (m + n) * (m + n) ≤ 2 ^ q) (hSize : m + n + 1 ≤ 2 ^ q)
    (hBase : 1 < base) (hCount : base ^ (vars + 1) + 1 ≤ 2 ^ q)
    (k : ℕ) (hk : k < base) (e : Fin vars →₀ ℕ) (he : ∀ i, e i < base) (bit : Fin (2 ^ q)) :
    let A := p.numerator.sylvester g.numerator m n
    let pencil := flattenedCharPencil (A.transpose * A)
    let count := base ^ (vars + 1)
    let width := integerGridDeterminantWidth count sampleBits
    let T := originalGramSchedule S q m n base count width a b
    (∀ i j, (pencil i j).totalDegree < base) →
    pencil.det.totalDegree < base →
    (∀ i : Fin count, |(radixMatrixSample base pencil (i.val : ℤ)).det| ≤ 2 ^ sampleBits) →
    fixedScaleDivisionCapacity (width + 1) width < 2 ^ q →
    T.contents input T.depth
      (radixExponent base (e.cons k) * (parallelDivisionSchedule q width).width + bit.val) =
      modularBit ((sylvesterGramCoeff p.numerator g.numerator m n k).coeff e : ZMod (2 ^
        (2 ^ q))) bit := by
  intro A pencil count width T hEntry hPencil hSamples hDivision
  let C := sylvesterGramPencilSchedule q (m + n) base count width
  let route := originalGramInputGate q m n a b
  let addr := radixExponent base (e.cons k) * (parallelDivisionSchedule q width).width + bit.val
  have hArg : (fun i : Fin C.literalCount => (route i.val).eval (S.contents input S.depth)) =
      gramRadixProductBits q base A :=
    originalGramInputGate_pack ha hb hm hn
  have h := congrFun (LayerSchedule.routeInto_contents S C route input) addr
  change T.contents input T.depth addr = _ at h
  rw [h, hArg]
  exact sylvesterGramPencilSchedule_coeff p.numerator g.numerator k base hq hFit hSize hBase hCount
    e he hk bit hEntry hPencil hSamples hDivision

end RelativizedClasses
