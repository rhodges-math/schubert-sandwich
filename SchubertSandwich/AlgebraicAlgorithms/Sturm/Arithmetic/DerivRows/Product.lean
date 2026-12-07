import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.DerivRows.ProductLayout

/-! # Exact coefficient prefixes for a product of symbolic Sturm rows -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial BigOperators

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ
private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev PrefixWidth (q : ℕ) := 2 ^ q * 2 ^ q

private noncomputable def multiplyRowFactor {R : Type*} [CommRing R] (count : ℕ)
    (p r : SymbolicSturmRow R) (o term factor : ℕ) : R :=
  if factor = 0 then
    if o < count then
      if term ≤ o then p.numerator.coeff term else 0
    else if o = count ∧ term = 0 then p.denominator else 0
  else if factor = 1 then
    if o < count then r.numerator.coeff (o - term) else r.denominator
  else 1

private theorem multiplyRowFactorGate_eval {q base count vars : ℕ} {left right
    : SturmRowPrefixLayout}
    {read : ℕ → Bool} {p r : SymbolicSturmRow (Coeff vars)}
    (hp : left.Reads q base count read p) (hr : right.Reads q base count read r)
    (o term factor : ℕ) (bit : Fin (PrefixWidth q)) :
    (sturmMultiplyRowFactorGate count left right o term factor bit.val).eval read =
      polynomialPrefixBits (radixWordPolynomial base (multiplyRowFactor count p r o term
        factor)) bit := by
  unfold sturmMultiplyRowFactorGate multiplyRowFactor
  by_cases h0 : factor = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    by_cases h : o < count
    · rw [ite_eq_left h, ite_eq_left h]
      by_cases ht : term ≤ o
      · rw [ite_eq_left ht, ite_eq_left ht]
        have ht' : term < count := ht.trans_lt h
        rw [SturmRowPrefixLayout.coefficientGate, ite_eq_left ht', AddressedGate.eval, Nat.zero_add]
        exact hp.1 ⟨term, ht'⟩ bit
      · rw [ite_eq_right ht, ite_eq_right ht, AddressedGate.eval, sturmPrefix_zero]
    · rw [ite_eq_right h, ite_eq_right h]
      by_cases ht : o = count ∧ term = 0
      · rw [ite_eq_left ht, ite_eq_left ht, AddressedGate.eval]
        exact hp.2 bit
      · rw [ite_eq_right ht, ite_eq_right ht, AddressedGate.eval, sturmPrefix_zero]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : factor = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h : o < count
      · rw [ite_eq_left h, ite_eq_left h]
        have ht : o - term < count := (Nat.sub_le o term).trans_lt h
        rw [SturmRowPrefixLayout.coefficientGate, ite_eq_left ht, AddressedGate.eval, Nat.zero_add]
        exact hr.1 ⟨o - term, ht⟩ bit
      · rw [ite_eq_right h, ite_eq_right h, AddressedGate.eval]
        exact hr.2 bit
    · rw [ite_eq_right h1, ite_eq_right h1, AddressedGate.eval, sturmPrefix_one]

private theorem multiplyRowFactor_product {R : Type*} [CommRing R] {N : ℕ} (hN : 1 < N)
    (count : ℕ) (p r : SymbolicSturmRow R) (o term : ℕ) :
    (∏ factor ∈ Finset.range N, multiplyRowFactor count p r o term factor) =
      if o < count then
        if term ≤ o then p.numerator.coeff term * r.numerator.coeff (o - term) else 0
      else if o = count ∧ term = 0 then p.denominator * r.denominator else 0 := by
  let a := if o < count then
    if term ≤ o then p.numerator.coeff term else 0
    else if o = count ∧ term = 0 then p.denominator else 0
  let b := if o < count then r.numerator.coeff (o - term) else r.denominator
  change (∏ factor ∈ Finset.range N, if factor = 0 then a else if factor = 1 then b else 1) = _
  rw [prod_sturm_two hN a b]
  dsimp only [a, b]
  split_ifs <;> simp only [zero_mul]

private theorem multiplyRowFactor_sum {R : Type*} [CommRing R] {N count : ℕ} (hN : 1 < N)
    (hc : count < N) (p r : SymbolicSturmRow R) (o : Fin (count + 1)) :
    (∑ term : Fin N, ∏ factor ∈ Finset.range N, multiplyRowFactor count p r o.val term.val factor) =
      if o.val < count then (p.mul r).numerator.coeff o.val else (p.mul r).denominator := by
  simp only [multiplyRowFactor_product hN]
  rw [Fin.sum_univ_eq_sum_range (fun term : ℕ =>
    if o.val < count then
      if term ≤ o.val then p.numerator.coeff term * r.numerator.coeff (o.val - term) else 0
    else if o.val = count ∧ term = 0 then p.denominator * r.denominator else 0)]
  by_cases h : o.val < count
  · simp only [h, ite_true]
    simp_rw [← Nat.lt_succ_iff]
    have hs : o.val + 1 ≤ N := by omega
    rw [sum_sturm_guard hs]
    change _ = (p.numerator * r.numerator).coeff o.val
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => p.numerator.coeff i * r.numerator.coeff j)]
  · have he : o.val = count := by
      have ho := o.isLt
      omega
    simp only [he, lt_irrefl, ite_false, eq_self, true_and]
    exact Finset.sum_ite_eq_of_mem' _ _ (fun _ => p.denominator * r.denominator)
      (Finset.mem_range.mpr (show 0 < N by omega))

private theorem multiplyRowBank_prefix {source : LayerSchedule} {q base count vars : ℕ}
    {left right : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin source.literalCount → Bool) (hN : 1 < 2 ^ q) (hc : count < 2 ^ q)
    (hp : left.Reads q base count (source.contents input source.depth) p)
    (hr : right.Reads q base count (source.contents input source.depth) r)
    (o : Fin (count + 1)) (bit : Fin (PrefixWidth q)) :
    let B := sturmMultiplyRowBank source.width q count left right
    let x : Fin source.width → Bool := fun i => source.contents input source.depth i.val
    B.contents x B.depth (o.val * (densePolynomialSumBank q q).width + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base
        (if o.val < count then (p.mul r).numerator.coeff o.val else (p.mul r).denominator))
          bit := by
  intro B x
  let H : Coeff vars →+* (Word q)[X] :=
    (Polynomial.mapRingHom (Int.castRingHom (Word q))).comp (radixPolynomial base)
  have hread : (bitSource source.width).contents x 0 = source.contents input source.depth := by
    funext k
    by_cases hk : k < source.width
    · exact bitSource_contents x ⟨k, hk⟩
    · exact (contents_zero_outside (bitSource source.width) x 0 k hk).trans
        (contents_zero_outside source input source.depth k hk).symm
  let i : Fin (2 ^ q) := o.castLE (Nat.succ_le_of_lt hc)
  have hf (o term f : Fin (2 ^ q)) (bit : Fin (PrefixWidth q)) :
      (sturmMultiplyRowFactorGate count left right o.val term.val f.val bit.val).eval
        ((bitSource source.width).contents x 0) =
      polynomialPrefixBits (H (multiplyRowFactor count p r o.val term.val f.val)) bit := by
    rw [hread]
    exact multiplyRowFactorGate_eval hp hr o.val term.val f.val bit
  refine (polynomialProductSums_routedContents (source := bitSource source.width)
    (factor := sturmMultiplyRowFactorGate count left right) x
    (fun i t f => H (multiplyRowFactor count p r i t f)) hf i bit).trans ?_
  apply congrArg (fun a => polynomialPrefixBits a bit)
  simp only [← map_prod H, ← map_sum H, i, Fin.val_castLE]
  exact congrArg H (multiplyRowFactor_sum hN hc p r o)

private theorem sturmMultiplyRowStage_prefix {source : LayerSchedule} {q base count vars : ℕ}
    {left right : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin source.literalCount → Bool) (hN : 1 < 2 ^ q) (hc : count < 2 ^ q)
    (hp : left.Reads q base count (source.contents input source.depth) p)
    (hr : right.Reads q base count (source.contents input source.depth) r)
    (o : Fin (count + 1)) (bit : Fin (PrefixWidth q)) :
    let S := sturmMultiplyRowStage source q count left right
    S.contents input S.depth (o.val * PrefixWidth q + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base
        (if o.val < count then (p.mul r).numerator.coeff o.val else (p.mul r).denominator))
          bit := by
  intro S
  let B := sturmMultiplyRowBank source.width q count left right
  let A := source.routeInto (B.carryAlong source.width)
    (B.carryRoute AddressedGate.copy AddressedGate.copy)
  let read : Fin source.width → Bool := fun i => source.contents input source.depth i.val
  let wire : Fin (sturmPackedRowWidth q count) := ⟨o.val * PrefixWidth q + bit.val,
    block_address_lt o bit⟩
  let address := o.val * (densePolynomialSumBank q q).width + bit.val
  have hbit : bit.val < (densePolynomialSumBank q q).width :=
    bit.isLt.trans_le ((densePolynomialLinearOp q false).resultCount_le.trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos q)))
  have haddr : address < B.width := by
    let i := o.castLE (Nat.succ_le_of_lt hc)
    exact (block_address_lt i (⟨bit.val, hbit⟩ : Fin (densePolynomialSumBank q q).width)).trans_le
      B.resultCount_le
  calc
    _ = (sturmMultiplyRowGather q wire.val).eval (A.contents input A.depth) :=
      sturmPackedOutput_read A (sturmPackedRowWidth q count) B.width source.width
        (sturmMultiplyRowGather q) input wire
    _ = A.contents input A.depth address := by
      simp only [wire, address, sturmMultiplyRowGather, block_address_div o bit,
        block_address_mod o bit,
        AddressedGate.eval]
    _ = (B.carryAlong source.width).contents (B.carryInputs read read) B.depth address :=
      congrFun (LayerSchedule.routeCarryAlong_contents source B source.width AddressedGate.copy
        AddressedGate.copy input) address
    _ = B.contents read B.depth address := B.carryAlong_core read read haddr
    _ = _ := multiplyRowBank_prefix input hN hc hp hr o bit

/-- Truncated row multiplication is exact at every stored coefficient and at the denominator. -/
theorem sturmMultiplyRowStage_reads {source : LayerSchedule} {q base count vars : ℕ}
    {left right : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin source.literalCount → Bool) (hN : 1 < 2 ^ q) (hc : count < 2 ^ q)
    (hp : left.Reads q base count (source.contents input source.depth) p)
    (hr : right.Reads q base count (source.contents input source.depth) r) :
    let S := sturmMultiplyRowStage source q count left right
    (SturmRowPrefixLayout.packed q count 0).Reads q base count (S.contents input S.depth)
      (p.mul r) := by
  intro S
  constructor
  · intro k bit
    let o : Fin (count + 1) := k.castLE (Nat.le_succ count)
    simpa only [SturmRowPrefixLayout.packed, Nat.zero_add, o, Fin.val_castLE, k.isLt,
      ite_true] using
      sturmMultiplyRowStage_prefix input hN hc hp hr o bit
  · intro bit
    let o : Fin (count + 1) := ⟨count, Nat.lt_succ_self _⟩
    simpa only [SturmRowPrefixLayout.packed, Nat.zero_add, o, Fin.val_mk, lt_irrefl,
      ite_false] using
      sturmMultiplyRowStage_prefix input hN hc hp hr o bit

end RelativizedClasses
