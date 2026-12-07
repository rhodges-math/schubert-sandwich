import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.RowDifference
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.SylvesterGramPencilBank

/-! # Exact coefficient reads for packed symbolic row subtraction -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial PolynomialSystems.Berkowitz

private abbrev Prefix (q : ℕ) := 2 ^ q * 2 ^ q
private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

private theorem sturmRowDifferenceRoute_pack {q count vars : ℕ} {a b : SturmRowPrefixLayout}
    {base : ℕ} {read : ℕ → Bool} {p r : SymbolicSturmRow (Coeff vars)}
    (ha : a.Reads q base count read p) (hb : b.Reads q base count read r) :
    let op := densePolynomialLinearOp q true
    (fun i : Fin (op.replicate count).literalCount => (sturmRowDifferenceRoute q i.val a
      b).eval read) =
      op.packBlocks (fun j : Fin count => carryInputs
        (polynomialPrefixBits (radixWordPolynomial base (p.numerator.coeff j.val)))
        (polynomialPrefixBits (radixWordPolynomial base (r.numerator.coeff j.val)))) := by
  intro op
  funext i
  obtain ⟨k, j, h⟩ := exists_block_address (show Fin (count * op.width) from i)
  rw [show i = ⟨k.val * op.width + j.val, block_address_lt k j⟩ from Fin.ext h, op.packBlocks_at]
  change (if (k.val * op.width + j.val) % op.width < Prefix q then
      .copy (a.numerator + (k.val * op.width + j.val) / op.width * a.stride +
        (k.val * op.width + j.val) % op.width)
    else if (k.val * op.width + j.val) % op.width < 2 * Prefix q then
      .copy (b.numerator + (k.val * op.width + j.val) / op.width * b.stride +
        ((k.val * op.width + j.val) % op.width - Prefix q))
    else AddressedGate.constant false).eval read = _
  rw [block_address_div k j, block_address_mod k j]
  change _ = if h : j.val < 2 * Prefix q then carryInputs
    (polynomialPrefixBits (radixWordPolynomial base (p.numerator.coeff k.val)))
    (polynomialPrefixBits (radixWordPolynomial base (r.numerator.coeff k.val))) ⟨j.val,
      h⟩ else false
  by_cases h₁ : j.val < Prefix q
  · have h₂ : j.val < 2 * Prefix q := by omega
    rw [ite_eq_left h₁, dite_eq_left h₂, AddressedGate.eval, carryInputs, dite_eq_left h₁]
    exact ha.1 k ⟨j.val, h₁⟩
  · rw [ite_eq_right h₁]
    by_cases h₂ : j.val < 2 * Prefix q
    · rw [ite_eq_left h₂, dite_eq_left h₂, AddressedGate.eval, carryInputs, dite_eq_right h₁]
      have hi : j.val - Prefix q < Prefix q := by omega
      exact hb.1 k ⟨j.val - Prefix q, hi⟩
    · rw [ite_eq_right h₂, dite_eq_right h₂, AddressedGate.eval]

private theorem sturmRowDifferenceBank_prefix {S : LayerSchedule} {q base count vars : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base count (S.contents input S.depth) p)
    (hb : b.Reads q base count (S.contents input S.depth) r)
    (k : Fin count) (bit : Fin (Prefix q)) :
    let op := densePolynomialLinearOp q true
    let B := sturmRowDifferenceBank S q count a b
    B.contents input B.depth (k.val * op.width + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base ((p.numerator - r.numerator).coeff
        k.val)) bit := by
  intro op B
  let T := op.replicate count
  let addr := k.val * op.width + bit.val
  let route (i : ℕ) := sturmRowDifferenceRoute q i a b
  let args (j : Fin count) := carryInputs
    (polynomialPrefixBits (radixWordPolynomial (q := q) base (p.numerator.coeff j.val)))
    (polynomialPrefixBits (radixWordPolynomial (q := q) base (r.numerator.coeff j.val)))
  let b' : Fin op.width := bit.castLE op.resultCount_le
  have hCore : addr < T.width := block_address_lt k b'
  have h := congrFun (S.routeCarryAlong_contents T S.width route .copy input) addr
  change B.contents input B.depth addr = _ at h
  rw [h, LayerSchedule.carryAlong_core _ _ _ hCore, sturmRowDifferenceRoute_pack ha hb]
  change (op.replicate count).contents (op.packBlocks args) op.depth (k.val * op.width + b'.val) = _
  rw [op.replicate_contents args op.depth k b']
  obtain ⟨i, j, h⟩ := exists_block_address bit
  have e : bit = polynomialPrefixAddress i j := Fin.ext h
  have hEval := densePolynomialLinearOp_eval true
    (radixWordPolynomial base (p.numerator.coeff k.val))
    (radixWordPolynomial base (r.numerator.coeff k.val)) i j
  rw [LayerSchedule.eval_eq_contents] at hEval
  have hBit : b'.val = (polynomialPrefixAddress i j).val := congrArg Fin.val e
  rw [hBit, e, polynomialPrefixBits_at, Polynomial.coeff_sub, radixWordPolynomial, map_sub,
    Polynomial.map_sub]
  simpa only [ite_true] using hEval

/-- The packed result contains the numerator difference and the original left denominator. -/
theorem sturmRowDifferenceStage_reads {S : LayerSchedule} {q base count vars : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base count (S.contents input S.depth) p)
    (hb : b.Reads q base count (S.contents input S.depth) r) :
    let T := sturmRowDifferenceStage S q count a b
    (SturmRowPrefixLayout.packed q count 0).Reads q base count (T.contents input T.depth)
      ⟨p.numerator - r.numerator, p.denominator⟩ := by
  intro T
  let B := sturmRowDifferenceBank S q count a b
  let op := densePolynomialLinearOp q true
  let core := op.replicate count
  let route (i : ℕ) := sturmRowDifferenceRoute q i a b
  let keep := sturmRowDifferenceGather q count core.width a
  constructor
  · intro k bit
    simp only [SturmRowPrefixLayout.packed, Nat.zero_add]
    let slot : Fin (sturmPackedRowWidth q count) :=
      ⟨k.val * Prefix q + bit.val, block_address_lt k.castSucc bit⟩
    change T.contents input T.depth slot.val = _
    have h := sturmPackedOutput_read B _ core.width S.width keep input slot
    change T.contents input T.depth slot.val = _ at h
    rw [h]
    change (if slot.val / Prefix q < count then .copy (slot.val / Prefix q * op.width +
      slot.val % Prefix q)
      else AddressedGate.copy (core.width + (a.denominator + slot.val % Prefix q))).eval
        (B.contents input B.depth) = _
    rw [show slot.val / Prefix q = k.val from block_address_div k.castSucc bit,
      show slot.val % Prefix q = bit.val from block_address_mod k.castSucc bit, ite_eq_left k.isLt,
      AddressedGate.eval]
    exact sturmRowDifferenceBank_prefix input ha hb k bit
  · intro bit
    simp only [SturmRowPrefixLayout.packed, Nat.zero_add]
    let slot : Fin (sturmPackedRowWidth q count) :=
      ⟨count * Prefix q + bit.val, block_address_lt (Fin.last count) bit⟩
    change T.contents input T.depth slot.val = _
    have h := sturmPackedOutput_read B _ core.width S.width keep input slot
    change T.contents input T.depth slot.val = _ at h
    rw [h]
    change (if slot.val / Prefix q < count then .copy (slot.val / Prefix q * op.width +
      slot.val % Prefix q)
      else AddressedGate.copy (core.width + (a.denominator + slot.val % Prefix q))).eval
        (B.contents input B.depth) = _
    rw [show slot.val / Prefix q = count from block_address_div (Fin.last count) bit,
      show slot.val % Prefix q = bit.val from block_address_mod (Fin.last count) bit,
      ite_eq_right (Nat.lt_irrefl _), AddressedGate.eval]
    exact (sturmCarryAll_retained S core route input (a.denominator + bit.val)).trans (ha.2 bit)

end RelativizedClasses
