import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadNegationLayout
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.SylvesterGramPencilBank

/-! # Exact signed prefixes of the negated endpoint row -/

namespace RelativizedClasses

open Polynomial PolynomialSystems

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ
private abbrev PWidth (q : ℕ) := 2 ^ q * 2 ^ q
private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem sturmSiteNegationGate_pack {q vars base count : ℕ} {layout : SturmRowPrefixLayout}
    {p : SymbolicSturmRow (Coeff vars)} (read : ℕ → Bool) (h : layout.Reads q base count read p) :
    let T := densePolynomialLinearOp q true
    let values := fun k : Fin count =>
      carryInputs (polynomialPrefixBits (q := q) 0)
        (polynomialPrefixBits (radixWordPolynomial base (p.numerator.coeff k.val)))
    (fun wire : Fin (T.replicate count).literalCount =>
      (sturmSiteNegationGate q count layout wire.val).eval read) = T.packBlocks values := by
  intro T values
  funext wire
  obtain ⟨slot, bit, he⟩ := exists_block_address (show Fin (count * T.width) from wire)
  have he' : wire = ⟨slot.val * T.width + bit.val, block_address_lt slot bit⟩ := Fin.ext he
  rw [he', LayerSchedule.packBlocks_at]
  change (if PWidth q ≤ (slot.val * T.width + bit.val) % T.width ∧
      (slot.val * T.width + bit.val) % T.width < T.literalCount then
    layout.coefficientGate 0 count ((slot.val * T.width + bit.val) / T.width)
      ((slot.val * T.width + bit.val) % T.width - PWidth q)
    else AddressedGate.constant false).eval read = _
  rw [block_address_div slot bit, block_address_mod slot bit]
  by_cases hBit : bit.val < T.literalCount
  · rw [dite_eq_left hBit]
    by_cases hLow : bit.val < PWidth q
    · rw [ite_eq_right (fun hi => (Nat.not_le_of_gt hLow) hi.1), AddressedGate.eval]
      change false = carryInputs (polynomialPrefixBits (q := q) 0)
        (polynomialPrefixBits (radixWordPolynomial base (p.numerator.coeff slot.val))) ⟨bit.val,
          hBit⟩
      rw [carryInputs, dite_eq_left hLow, polynomialPrefixBits_zero]
    · rw [ite_eq_left ⟨Nat.le_of_not_gt hLow, hBit⟩]
      have hPart : bit.val - PWidth q < PWidth q := by
        change bit.val < 2 * PWidth q at hBit
        omega
      change _ = carryInputs (polynomialPrefixBits (q := q) 0)
        (polynomialPrefixBits (radixWordPolynomial base (p.numerator.coeff slot.val))) ⟨bit.val,
          hBit⟩
      rw [carryInputs, dite_eq_right hLow]
      simp only [SturmRowPrefixLayout.coefficientGate, ite_eq_left slot.isLt, AddressedGate.eval,
        Nat.zero_add]
      exact h.1 slot ⟨bit.val - PWidth q, hPart⟩
  · rw [ite_eq_right (fun hi => hBit hi.2), dite_eq_right hBit, AddressedGate.eval]

private theorem sturmSiteNegationBank_read {S : LayerSchedule} {q vars base count : ℕ}
    {layout : SturmRowPrefixLayout} {p : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool) (h : layout.Reads q base count (S.contents input S.depth) p)
    (k : Fin count) (bit : Fin (PWidth q)) :
    let T := densePolynomialLinearOp q true
    let B := sturmSiteNegationBank S q count layout
    B.contents input B.depth (k.val * T.width + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base (p.neg.numerator.coeff k.val)) bit := by
  intro T B
  let A := T.replicate count
  let values (k : Fin count) := carryInputs (polynomialPrefixBits (q := q) 0)
    (polynomialPrefixBits (radixWordPolynomial base (p.numerator.coeff k.val)))
  let old (i : Fin S.width) := S.contents input S.depth i.val
  let part : Fin T.width := bit.castLE T.resultCount_le
  have hWire : k.val * T.width + part.val < A.width := block_address_lt k part
  have hInput := sturmSiteNegationGate_pack (S.contents input S.depth) h
  have hCarry := LayerSchedule.routeCarryAlong_contents S A S.width
    (sturmSiteNegationGate q count layout) AddressedGate.copy input
  rw [hInput] at hCarry
  change B.contents input B.depth = (A.carryAlong S.width).contents (A.carryInputs (T.packBlocks
    values) old) A.depth
    at hCarry
  rw [hCarry]
  change (A.carryAlong S.width).contents (A.carryInputs (T.packBlocks values) old) A.depth
    (k.val * T.width + part.val) = _
  rw [A.carryAlong_core _ _ hWire, T.replicate_contents values A.depth k part]
  have hCore := (T.eval_eq_contents (values k) bit).symm
  obtain ⟨d, b, hbit⟩ := exists_block_address bit
  have he : bit = polynomialPrefixAddress d b := Fin.ext hbit
  refine hCore.trans ?_
  rw [he, polynomialPrefixBits_at]
  have hNeg := densePolynomialLinearOp_eval true 0
    (radixWordPolynomial (q := q) base (p.numerator.coeff k.val)) d b
  simp only [ite_true, zero_sub] at hNeg
  change _ = modularBit ((radixWordPolynomial base ((-p.numerator).coeff k.val)).coeff d.val) b
  rw [Polynomial.coeff_neg]
  let H : Coeff vars →+* Polynomial (Word q) :=
    (Polynomial.mapRingHom (Int.castRingHom (Word q))).comp (radixPolynomial base)
  change _ = modularBit ((H (-p.numerator.coeff k.val)).coeff d.val) b
  rw [map_neg]
  exact hNeg

/-- The new first row represents the negative polynomial with its original denominator. -/
theorem sturmSiteNegatedRow_reads {S : LayerSchedule} {q vars base count : ℕ}
    {layout : SturmRowPrefixLayout} {p : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool) (h : layout.Reads q base count (S.contents input
      S.depth) p) :
    let C := sturmSiteNegatedRow S q count layout
    (SturmRowPrefixLayout.packed q count 0).Reads q base count (C.contents input C.depth)
      p.neg := by
  intro C
  let T := densePolynomialLinearOp q true
  let A := T.replicate count
  let B := sturmSiteNegationBank S q count layout
  constructor
  · intro j bit
    let k := j.castSucc
    let pos : Fin (sturmPackedRowWidth q count) := ⟨k.val * PWidth q + bit.val,
      block_address_lt k bit⟩
    simp only [SturmRowPrefixLayout.packed, Nat.zero_add]
    change C.contents input C.depth pos.val = _
    refine (sturmPackedOutput_read B (sturmPackedRowWidth q count) A.width S.width
      (sturmSiteNegationPack q count layout) input pos).trans ?_
    have hj : k.val < count := j.isLt
    simp only [pos, sturmSiteNegationPack, block_address_div k bit, block_address_mod k bit,
      ite_eq_left hj, AddressedGate.eval]
    exact sturmSiteNegationBank_read input h j bit
  · intro bit
    let k := Fin.last count
    let pos : Fin (sturmPackedRowWidth q count) := ⟨k.val * PWidth q + bit.val,
      block_address_lt k bit⟩
    simp only [SturmRowPrefixLayout.packed, Nat.zero_add]
    change C.contents input C.depth pos.val = _
    refine (sturmPackedOutput_read B (sturmPackedRowWidth q count) A.width S.width
      (sturmSiteNegationPack q count layout) input pos).trans ?_
    have hk : ¬ k.val < count := Nat.lt_irrefl _
    simp only [pos, sturmSiteNegationPack, block_address_div k bit, block_address_mod k bit,
      ite_eq_right hk, AddressedGate.eval]
    refine (sturmCarryAll_retained S A (sturmSiteNegationGate q count layout) input
      (layout.denominator + bit.val)).trans ?_
    exact h.2 bit

end RelativizedClasses
