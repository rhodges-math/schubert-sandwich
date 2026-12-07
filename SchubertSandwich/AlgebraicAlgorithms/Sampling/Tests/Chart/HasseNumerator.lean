import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelDerivative

/-! # Ordinary derivative numerators along the low radix digit -/

namespace RelativizedClasses

open Complexity Polynomial Finset
open scoped BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- A valid row reads inside its own base-variable coefficient slice. -/
def chartHasseNumerator {R : Type*} [Semiring R] (p : Polynomial R)
    (count base order address : ℕ) : R :=
  if address < count ∧ address % base + order < base then
    (address % base + order).descFactorial order • p.coeff (address + order)
  else 0

/-- Load the shifted coefficient and the factors of the low digit's falling factorial. -/
def chartHasseFactorGate (q count base order address term factor bit : ℕ) : AddressedGate :=
  let top := address % base + order
  if factor = 0 then
    if term = 0 ∧ (address < count ∧ top < base) ∧ address + order < 2 ^ q then
      .copy ((address + order) * 2 ^ q + bit)
    else .constant false
  else if factor ≤ order then .constant ((top - (factor - 1)).testBit bit)
  else .constant (decide (bit = 0))

private def chartHasseFactorValue {q : ℕ} (p : Polynomial (Word q))
    (count base order address term factor : ℕ) : Word q :=
  let top := address % base + order
  if factor = 0 then
    if term = 0 ∧ address < count ∧ top < base then p.coeff (address + order) else 0
  else if factor ≤ order then (top - (factor - 1) : ℕ) else 1

private abbrev chartHasseNumeratorTensor (q count base order : ℕ) : LayerSchedule :=
  wordProductSums (bitSource (2 ^ q * 2 ^ q)) q
    (wordProductFactorRoute q (chartHasseFactorGate q count base order))

/-- One dense output word per flattened monomial address. -/
abbrev chartHasseNumeratorSchedule (q count base order : ℕ) : LayerSchedule :=
  (chartHasseNumeratorTensor q count base order).routeInto (bitSource (2 ^ q * 2 ^ q))
    (fun wire => .copy (wire / 2 ^ q * (wordSumSchedule q).width + wire % 2 ^ q))

private theorem chartHasseFactorGate_eval {q : ℕ} (p : Polynomial (Word q))
    (hp : p.natDegree < 2 ^ q) (count base order : ℕ) (address term factor bit : Fin (2 ^ q)) :
    (chartHasseFactorGate q count base order address.val term.val factor.val bit.val).eval
      ((bitSource _).contents (polynomialPrefixBits p) 0) =
      modularBit (chartHasseFactorValue p count base order address.val term.val factor.val)
        bit := by
  unfold chartHasseFactorGate chartHasseFactorValue
  by_cases hZero : factor.val = 0
  · rw [ite_eq_left hZero, ite_eq_left hZero]
    by_cases hRow : term.val = 0 ∧ address.val < count ∧ address.val % base + order < base
    · rw [ite_eq_left hRow]
      by_cases hShift : address.val + order < 2 ^ q
      · rw [ite_eq_left ⟨hRow.1, hRow.2, hShift⟩, AddressedGate.eval]
        let i := polynomialPrefixAddress (⟨address.val + order, hShift⟩ : Fin (2 ^ q)) bit
        exact (bitSource_contents (polynomialPrefixBits p) i).trans (polynomialPrefixBits_at p _ _)
      · rw [ite_eq_right (fun h => hShift h.2.2), AddressedGate.eval,
          coeff_eq_zero_of_natDegree_lt (hp.trans_le (Nat.le_of_not_gt hShift))]
        simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
    · rw [ite_eq_right (fun h => hRow ⟨h.1, h.2.1⟩), ite_eq_right hRow, AddressedGate.eval]
      simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
  · rw [ite_eq_right hZero, ite_eq_right hZero]
    by_cases hFactor : factor.val ≤ order
    · rw [ite_eq_left hFactor, ite_eq_left hFactor, AddressedGate.eval, modularBit_natCast]
    · rw [ite_eq_right hFactor, ite_eq_right hFactor, AddressedGate.eval, modularBit_one]

private theorem chartHasseFactorProduct {q : ℕ} (p : Polynomial (Word q))
    (count base order address term : ℕ) (hOrder : order < 2 ^ q) :
    (∏ factor ∈ range (2 ^ q), chartHasseFactorValue p count base order address term factor) =
      if term = 0 then chartHasseNumerator p count base order address else 0 := by
  let value := chartHasseFactorValue p count base order address term
  let top := address % base + order
  have hRange : (∏ j ∈ range (order + 1), value j) = ∏ j ∈ range (2 ^ q), value j := by
    apply prod_subset (range_subset_range.mpr (Nat.succ_le_of_lt hOrder))
    intro j _ hj
    have h : order < j := by simpa only [mem_range, Nat.lt_succ_iff, not_le] using hj
    simp only [value, chartHasseFactorValue, ite_eq_right (by omega : j ≠ 0), ite_eq_right
      (not_le.mpr h)]
  change (∏ j ∈ range (2 ^ q), value j) = _
  rw [← hRange, Finset.prod_range_succ']
  have hFactors : (∏ j ∈ range order, value (j + 1)) = (top.descFactorial order : Word q) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply prod_congr rfl
    intro j hj
    have h := Nat.succ_le_of_lt (mem_range.mp hj)
    simp only [value, chartHasseFactorValue, Nat.add_one_ne_zero, ite_false, ite_eq_left h,
      Nat.add_sub_cancel, top]
  rw [hFactors]
  change _ * (if term = 0 ∧ address < count ∧ top < base then p.coeff (address + order) else 0) = _
  unfold chartHasseNumerator
  by_cases h : term = 0
  · simp only [h, true_and, ite_true]
    by_cases hg : address < count ∧ top < base
    · rw [ite_eq_left hg, ite_eq_left hg, nsmul_eq_mul]
    · rw [ite_eq_right hg, ite_eq_right hg, mul_zero]
  · rw [ite_eq_right (fun hg => h hg.1), ite_eq_right h, mul_zero]

/-- The circuit computes the exact masked derivative numerator on every dense slot. -/
theorem chartHasseNumeratorSchedule_eval {q : ℕ} (p : Polynomial (Word q))
    (hp : p.natDegree < 2 ^ q) (count base order : ℕ) (hOrder : order < 2 ^ q)
    (d bit : Fin (2 ^ q)) :
    (chartHasseNumeratorSchedule q count base order).circuit.eval (polynomialPrefixBits p)
      (polynomialPrefixAddress d bit) = modularBit (chartHasseNumerator p count base order
        d.val) bit := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    polynomialPrefixAddress, block_address_div d bit, block_address_mod d bit, AddressedGate.eval]
  refine (wordProductSums_routedContents (source := bitSource (2 ^ q * 2 ^ q))
    (factor := chartHasseFactorGate q count base order) (polynomialPrefixBits p)
    (chartHasseFactorValue p count base order) (chartHasseFactorGate_eval p hp count base order)
      d bit).trans ?_
  congr 1
  simp_rw [chartHasseFactorProduct p count base order _ _ hOrder]
  classical
  rw [Finset.sum_eq_single (0 : Fin (2 ^ q))]
  · rfl
  · intro j _ hj
    exact ite_eq_right (fun h => hj (Fin.ext h))
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem chartHasseFactorDirectory {q count base order : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat count) (hb : DirectoryNat base) (ho : DirectoryNat order)
    {shape : List Bool → List Bool} {address term factor bit : List Bool → ℕ}
    (hs : shape ∈ FP) (hd : DirectoryNat address) (ht : DirectoryNat term)
    (hf : DirectoryNat factor) (hi : DirectoryNat bit) :
    DirectoryGate (fun x => chartHasseFactorGate (q (shape x)) (count (shape x))
      (base (shape x)) (order (shape x)) (address x) (term x) (factor x) (bit x)) := by
  let n := (DirectoryNat.twoPow hq).comp hs
  let b := hb.comp hs
  let o := ho.comp hs
  let zero := DirectoryNat.constant 0
  let one := DirectoryNat.constant 1
  let top := (hd.mod b).add o
  let shift := hd.add o
  let valid := (hd.lt (hc.comp hs)).and (top.lt b)
  exact .branch (hf.eq zero)
    (.branch ((ht.eq zero).and (valid.and (shift.lt n))) (.copy ((shift.mul n).add hi))
      (DirectoryGate.constant false))
    (.branch (hf.le o) (.literal ((top.sub (hf.sub one)).testBit hi)) (.test (hi.eq zero)))

/-- The low-digit guard and shifted source address are compactly computable. -/
theorem chartHasseNumeratorSchedule_directory {q count base order : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat count) (hb : DirectoryNat base) (ho : DirectoryNat order) :
    LayerDirectory (fun x => chartHasseNumeratorSchedule (q x) (count x) (base x) (order x)) := by
  let n := DirectoryNat.twoPow hq
  let dims := n.mul n
  have route : DirectoryRouter (fun x _ wire =>
      wordProductFactorRoute (q x) (chartHasseFactorGate (q x) (count x) (base x) (order
        x)) wire) := by
    apply wordProductFactorDirectory hq
    intro shape d term factor bit hs hd ht hf hi
    exact chartHasseFactorDirectory hq hc hb ho hs hd ht hf hi
  have tensor : LayerDirectory (fun x => chartHasseNumeratorTensor (q x) (count x) (base x)
    (order x)) :=
    wordProductSumsDirectory (LayerDirectory.source dims) hq route
  apply tensor.routeInto (LayerDirectory.source dims)
  intro packet _ wire hp _ hi
  let w := n.comp hp
  exact .copy (((hi.div w).mul ((wordSumDirectory hq).width.comp hp)).add (hi.mod w))

end RelativizedClasses
