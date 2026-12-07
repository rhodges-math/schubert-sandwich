import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.ScaledFactors

/-! # Exact outputs from the factored signed remainder bank -/

namespace RelativizedClasses

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

open PolynomialSystems
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Each accumulated scaled product slot reads the exact radix-encoded value of its symbolic sum of
products. -/
theorem sturmScaledProducts_prefix {q vars sampleBits : ℕ} (hq : 0 < q) (base count : ℕ)
    (t : SturmMatrixTag) (ht : t.order + 1 ≤ 2 ^ q)
    (hb : 1 < base) (heCount : base ^ vars + 1 ≤ 2 ^ q)
    (p r : (Coeff vars)[X]) (leftScale : Coeff vars) (hp : p.natDegree < count)
      (hr : r.natDegree < count)
    (hGrid : SturmGridBounds base t p r sampleBits)
    (hw : fixedScaleDivisionCapacity (integerGridDeterminantWidth (base ^ vars) sampleBits + 1)
      (integerGridDeterminantWidth (base ^ vars) sampleBits) < 2 ^ q)
    (power : ℕ) (output : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let S := sturmScaledProducts q t count ec width power
    S.contents (sturmScaledInputs base count t ec width p r leftScale) S.depth
      (output.val * (densePolynomialSumBank q q).width + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base
        (sturmScaledProductValue t p r leftScale (2 ^ q) power output.val)) bit := by
  intro ec width S
  let H : Coeff vars →+* (Word q)[X] :=
    (Polynomial.mapRingHom (Int.castRingHom (Word q))).comp (radixPolynomial base)
  let value := fun o j k =>
    H ((sturmScaledFactor power o j k).value t p r leftScale (2 ^ q) power j)
  have run := polynomialProductSums_routedContents
    (source := sturmScaledArithmeticFrame q t count ec width) (factor := sturmScaledFactorGate q t
      count ec width power)
    (sturmScaledInputs base count t ec width p r leftScale) value
    (fun o j k b => sturmScaledFactorGate_eval hq base count t ht hb heCount p r leftScale hp hr
      hGrid hw power o j k b) output bit
  rw [run]
  change polynomialPrefixBits (∑ j : Fin (2 ^ q), ∏ k ∈ Finset.range (2 ^ q),
    H ((sturmScaledFactor power output.val j.val k).value t p r leftScale (2 ^ q) power
      j.val)) bit =
      polynomialPrefixBits (H (sturmScaledProductValue t p r leftScale (2 ^ q) power
        output.val)) bit
  simp only [← map_prod H, ← map_sum H, sturmScaledProductValue]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]

end RelativizedClasses

/-! # Two prefix routes for the cleared remainder arithmetic -/

namespace RelativizedClasses

open Complexity

/-- The two operands can be read from arbitrary prefix offsets. -/
def sturmPrefixPairGate (width left right wire : ℕ) : AddressedGate :=
  if wire < width then .copy (left + wire) else .copy (right + (wire - width))

/-- The gate packing two prefixes at specified offsets is polynomial-time addressable. -/
theorem sturmPrefixPairGate_directory {width left right wire : List Bool → ℕ}
    (hw : DirectoryNat width) (hl : DirectoryNat left) (hr : DirectoryNat right)
      (hi : DirectoryNat wire) :
    DirectoryGate (fun x => sturmPrefixPairGate (width x) (left x) (right x) (wire x)) :=
  .branch (hi.lt hw) (.copy (hl.add hi)) (.copy (hr.add (hi.sub hw)))

/-- Reading the pair route concatenates the two source prefixes exactly. -/
theorem sturmPrefixPairGate_pack {width left right : ℕ} (read : ℕ → Bool)
    (u v : Fin width → Bool)
    (hu : ∀ i : Fin width, read (left + i.val) = u i)
    (hv : ∀ i : Fin width, read (right + i.val) = v i) :
    (fun i : Fin (2 * width) => (sturmPrefixPairGate width left right i.val).eval read)
      = carryInputs u v := by
  funext i
  unfold sturmPrefixPairGate carryInputs
  by_cases h : i.val < width
  · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
    exact hu ⟨i.val, h⟩
  · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
    exact hv ⟨i.val - width, by omega⟩

/-- Subtract the first two outputs and carry the third alongside them. -/
abbrev sturmScaledDifference (source : LayerSchedule) (q : ℕ) : LayerSchedule :=
  let W := 2 ^ q * 2 ^ q
  let B := (densePolynomialSumBank q q).width
  let A := densePolynomialLinearOp q true
  source.routeInto (A.carryAlong W)
    (A.carryRoute (sturmPrefixPairGate W 0 B) (fun i => .copy (2 * B + i)))

/-- The subtraction stage for the first two scaled product slots has a polynomial-time directory. -/
theorem sturmScaledDifferenceDirectory {source : List Bool → LayerSchedule} (hs : LayerDirectory
    source)
    {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => sturmScaledDifference (source x) (q x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let B := densePolynomialSumBankDirectory hq hq
  apply hs.routeCarryAlong (densePolynomialLinearOpDirectory hq true) W
  · intro shape layer wire hx _ hi
    exact sturmPrefixPairGate_directory (W.comp hx) (.constant 0) (B.width.comp hx) hi
  · intro shape layer wire hx _ hi
    exact .copy (((DirectoryNat.constant 2).mul (B.width.comp hx)).add hi)

/-- The final convolution multiplies the difference by its cleared denominator. -/
abbrev sturmScaledFinish (source : LayerSchedule) (q : ℕ) : LayerSchedule :=
  (sturmScaledDifference source q).routeInto (convolutionSeparated q)
    (sturmPrefixPairGate (2 ^ q * 2 ^ q) 0 (densePolynomialLinearOp q true).width)

/-- The stage that finishes the scaled difference and multiplication has a polynomial-time
directory. -/
theorem sturmScaledFinishDirectory {source : List Bool → LayerSchedule} (hs : LayerDirectory source)
    {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => sturmScaledFinish (source x) (q x)) := by
  let N := DirectoryNat.twoPow hq
  let A := densePolynomialLinearOpDirectory hq true
  apply (sturmScaledDifferenceDirectory hs hq).routeInto (convolutionSeparatedDirectory hq)
  intro shape layer wire hx _ hi
  exact sturmPrefixPairGate_directory ((N.mul N).comp hx) (.constant 0) (A.width.comp hx) hi

/-- Combine the scaled products, subtract the first two and multiply their difference by the
third. -/
abbrev sturmScaledArithmetic (q : ℕ) (t : PolynomialSystems.SturmMatrixTag)
    (count ec width power : ℕ) : LayerSchedule :=
  sturmScaledFinish (sturmScaledProducts q t count ec width power) q

/-- The complete scaled row arithmetic schedule has a polynomial-time directory. -/
theorem sturmScaledArithmeticDirectory {q count ec width power : List Bool → ℕ}
    {t : List Bool → PolynomialSystems.SturmMatrixTag} (hq : UnaryFn q)
    (hQ : FPPred (fun x => (t x).quotient = true))
    (hm : DirectoryNat (fun x => (t x).leftDegree))
    (hn : DirectoryNat (fun x => (t x).rightDegree))
    (hj : DirectoryNat (fun x => (t x).candidate))
    (hc : DirectoryNat count) (he : DirectoryNat ec) (hw : DirectoryNat width)
    (hp : DirectoryNat power) :
    LayerDirectory (fun x => sturmScaledArithmetic (q x) (t x) (count x) (ec x) (width x)
      (power x)) :=
  sturmScaledFinishDirectory (sturmScaledProductsDirectory hq hQ hm hn hj hc he hw hp) hq

end RelativizedClasses

/-! # The final subtraction and multiplication of the three saved prefixes -/

namespace RelativizedClasses

open scoped Polynomial


private theorem sturmScaledDifference_prefix {source : LayerSchedule} {q : ℕ}
    (input : Fin source.literalCount → Bool) (p r : (Word q)[X])
    (hp : ∀ i : Fin (2 ^ q * 2 ^ q), source.contents input source.depth i.val
      = polynomialPrefixBits p i)
    (hr : ∀ i : Fin (2 ^ q * 2 ^ q),
      source.contents input source.depth ((densePolynomialSumBank q q).width + i.val)
        = polynomialPrefixBits r i)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let S := sturmScaledDifference source q
    S.contents input S.depth bit.val = polynomialPrefixBits (p - r) bit := by
  intro S
  let A := densePolynomialLinearOp q true
  have hPack := sturmPrefixPairGate_pack (left := 0) (right := (densePolynomialSumBank q q).width)
    (source.contents input source.depth) (polynomialPrefixBits p) (polynomialPrefixBits r)
    (fun i => by simpa only [Nat.zero_add] using hp i) hr
  have hbit : bit.val < A.width := bit.isLt.trans_le A.resultCount_le
  dsimp only [S, sturmScaledDifference]
  rw [LayerSchedule.routeCarryAlong_contents, hPack, LayerSchedule.carryAlong_core _ _ _ hbit]
  rw [← LayerSchedule.eval_eq_contents]
  obtain ⟨j, b, he⟩ := exists_block_address bit
  rw [show bit = polynomialPrefixAddress j b from Fin.ext he, polynomialPrefixBits_at]
  exact densePolynomialLinearOp_eval true p r j b

private theorem sturmScaledDifference_scale {source : LayerSchedule} {q : ℕ}
    (input : Fin source.literalCount → Bool) (a : (Word q)[X])
    (ha : ∀ i : Fin (2 ^ q * 2 ^ q), source.contents input source.depth
      (2 * (densePolynomialSumBank q q).width + i.val) = polynomialPrefixBits a i)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let S := sturmScaledDifference source q
    S.contents input S.depth ((densePolynomialLinearOp q true).width + bit.val) =
      polynomialPrefixBits a bit := by
  intro S
  dsimp only [S, sturmScaledDifference]
  rw [LayerSchedule.routeCarryAlong_contents, LayerSchedule.carryAlong_retained _ _ _ le_rfl bit]
  exact ha bit

/-- The final three-prefix calculation is subtraction followed by multiplication. -/
theorem sturmScaledFinish_prefix {source : LayerSchedule} {q : ℕ}
    (input : Fin source.literalCount → Bool) (p r a : (Word q)[X])
    (hp : ∀ i : Fin (2 ^ q * 2 ^ q), source.contents input source.depth i.val
      = polynomialPrefixBits p i)
    (hr : ∀ i : Fin (2 ^ q * 2 ^ q), source.contents input source.depth
      ((densePolynomialSumBank q q).width + i.val) = polynomialPrefixBits r i)
    (ha : ∀ i : Fin (2 ^ q * 2 ^ q), source.contents input source.depth
      (2 * (densePolynomialSumBank q q).width + i.val) = polynomialPrefixBits a i)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let S := sturmScaledFinish source q
    S.contents input S.depth bit.val = polynomialPrefixBits ((p - r) * a) bit := by
  intro S
  let D := sturmScaledDifference source q
  have hPack := sturmPrefixPairGate_pack (left := 0) (right := (densePolynomialLinearOp q
    true).width)
    (D.contents input D.depth) (polynomialPrefixBits (p - r)) (polynomialPrefixBits a)
    (fun i => by
      rw [show 0 + i.val = i.val from Nat.zero_add _]
      exact sturmScaledDifference_prefix input p r hp hr i)
    (sturmScaledDifference_scale input a ha)
  dsimp only [S, sturmScaledFinish]
  rw [LayerSchedule.routeInto_contents, hPack, ← LayerSchedule.eval_eq_contents]
  exact convolutionSeparated_eval (p - r) a bit

end RelativizedClasses

/-! # The cleared signed remainder coefficient, computed by the routed schedule -/

namespace RelativizedClasses

open PolynomialSystems
open scoped Polynomial


/-- The output prefix encodes the difference of the first two scaled product values multiplied by
the third. -/
theorem sturmScaledArithmetic_value {q vars sampleBits : ℕ} (base count : ℕ)
    (t : SturmMatrixTag) (ht : t.order + 1 ≤ 2 ^ q) (hThree : 3 ≤ 2 ^ q)
    (hb : 1 < base) (heCount : base ^ vars + 1 ≤ 2 ^ q)
    (p r : (Coeff vars)[X]) (leftScale : Coeff vars) (hp : p.natDegree < count)
      (hr : r.natDegree < count)
    (hGrid : SturmGridBounds base t p r sampleBits)
    (hw : fixedScaleDivisionCapacity (integerGridDeterminantWidth (base ^ vars) sampleBits + 1)
      (integerGridDeterminantWidth (base ^ vars) sampleBits) < 2 ^ q)
    (power : ℕ) (bit : Fin (2 ^ q * 2 ^ q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let S := sturmScaledArithmetic q t count ec width power
    let values := sturmScaledProductValue t p r leftScale (2 ^ q) power
    S.contents (sturmScaledInputs base count t ec width p r leftScale) S.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base ((values 0 - values 1) * values 2)) bit := by
  intro ec width S values
  have hq : 0 < q := by
    by_contra! h
    have h0 : q = 0 := by omega
    subst q
    omega
  let H : Coeff vars →+* (Word q)[X] :=
    (Polynomial.mapRingHom (Int.castRingHom (Word q))).comp (radixPolynomial base)
  let A := sturmScaledProducts q t count ec width power
  let input := sturmScaledInputs (q := q) base count t ec width p r leftScale
  let B := (densePolynomialSumBank q q).width
  have hread (j : Fin (2 ^ q)) (b : Fin (2 ^ q * 2 ^ q)) :
      A.contents input A.depth (j.val * B + b.val) = polynomialPrefixBits (H (values j.val)) b :=
    sturmScaledProducts_prefix hq base count t ht hb heCount p r leftScale hp hr hGrid hw power j b
  let j₀ : Fin (2 ^ q) := ⟨0, by omega⟩
  let j₁ : Fin (2 ^ q) := ⟨1, by omega⟩
  let j₂ : Fin (2 ^ q) := ⟨2, by omega⟩
  have h := sturmScaledFinish_prefix (source := A)
    input (H (values 0)) (H (values 1)) (H (values 2))
    (fun b => by
      have h0 : j₀.val * B + b.val = b.val := by
        change 0 * B + b.val = b.val
        rw [Nat.zero_mul, Nat.zero_add]
      have h := hread j₀ b
      rw [h0] at h
      exact h)
    (fun b => by
      have h1 : j₁.val * B + b.val = B + b.val := by
        change 1 * B + b.val = B + b.val
        rw [Nat.one_mul]
      have h := hread j₁ b
      rw [h1] at h
      exact h)
    (fun b => hread j₂ b)
    bit
  change _ = polynomialPrefixBits (H ((values 0 - values 1) * values 2)) bit
  rw [map_mul, map_sub]
  exact h

/-- With the triangular tags the final output is the symbolic polynomial whose
specialized sign is the signed Sturm remainder coefficient. -/
theorem sturmScaledArithmetic_prefix {q vars sampleBits : ℕ} (base count m n power : ℕ)
    (ht : m - n + 1 + 1 ≤ 2 ^ q) (hThree : 3 ≤ 2 ^ q) (hDegrees : n ≤ m)
    (hb : 1 < base) (heCount : base ^ vars + 1 ≤ 2 ^ q) (hPower : power < 2 ^ q - 1)
    (a b : SymbolicSturmRow (Coeff vars)) (ha : a.numerator.natDegree < count)
    (hbNum : b.numerator.natDegree < count)
    (hGrid : SturmGridBounds base ⟨true, m, n, 0⟩ a.numerator b.numerator sampleBits)
    (hw : fixedScaleDivisionCapacity (integerGridDeterminantWidth (base ^ vars) sampleBits + 1)
      (integerGridDeterminantWidth (base ^ vars) sampleBits) < 2 ^ q)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let t : SturmMatrixTag := ⟨true, m, n, 0⟩
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let S := sturmScaledArithmetic q t count ec width power
    S.contents (sturmScaledInputs base count t ec width a.numerator b.numerator a.denominator)
      S.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base ((a.remainder b m n).coefficientSign
        power)) bit := by
  intro t ec width S
  let V := sturmScaledProductValue t a.numerator b.numerator a.denominator (2 ^ q) power
  have h := sturmScaledArithmetic_value base count t ht hThree hb heCount
    a.numerator b.numerator a.denominator ha hbNum hGrid hw power bit
  change S.contents (sturmScaledInputs base count t ec width a.numerator b.numerator a.denominator)
    S.depth bit.val =
    polynomialPrefixBits (radixWordPolynomial base ((V 0 - V 1) * V 2)) bit at h
  dsimp only [V] at h
  rw [sturmScaledProductValue_left _ _ _ _ (by omega),
    sturmScaledProductValue_product _ _ _ _ (by omega) (by omega),
    sturmScaledProductValue_scale _ _ _ _ (by omega)] at h
  rw [a.remainder_coefficientSign_rowValue b m n power (2 ^ q) hDegrees (by omega) hPower]
  exact h

end RelativizedClasses
