import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedRem.Retention

/-! # Read the selected remainder, including zero and low-degree dividends -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

private abbrev W (q : ℕ) := 2 ^ q * 2 ^ q
private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

private theorem sturmRemainderGuardSlot {q base count vars m n original : ℕ}
    {read : ℕ → Bool} {a : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (zeroDividend : Bool) (k : Fin (count + 1)) (bit : Fin (W q))
    (hOriginal : a.Reads q base count (fun i => read (original + i)) p)
    (hDifference : n ≤ m → (SturmRowPrefixLayout.packed q count 0).Reads q base count read
      (p.remainder r m n)) :
    let row := if zeroDividend then SymbolicSturmRow.ofPolynomial 0 else p.remainder r m n
    (sturmRemainderGuardGate q count m n original zeroDividend a (k.val * W q + bit.val)).eval
      read =
      polynomialPrefixBits (radixWordPolynomial base
        (if k.val < count then row.numerator.coeff k.val else row.denominator)) bit := by
  intro row
  change (if zeroDividend then AddressedGate.constant (decide (k.val * W q + bit.val = count * W q))
    else if m < n then
      if (k.val * W q + bit.val) / W q < count then
        .copy (original + (a.numerator + (k.val * W q + bit.val) / W q * a.stride +
          (k.val * W q + bit.val) % W q))
      else .copy (original + (a.denominator + (k.val * W q + bit.val) % W q))
    else .copy (k.val * W q + bit.val)).eval read = _
  rw [block_address_div k bit, block_address_mod k bit]
  by_cases hz : zeroDividend = true
  · rw [ite_eq_left hz, AddressedGate.eval]
    rw [show row = SymbolicSturmRow.ofPolynomial 0 from ite_eq_left hz]
    by_cases hk : k.val < count
    · rw [ite_eq_left hk]
      change decide (k.val * W q + bit.val = count * W q) =
        polynomialPrefixBits (radixWordPolynomial base ((0 : Polynomial (Coeff vars)).coeff
          k.val)) bit
      have hLt : k.val * W q + bit.val < count * W q := block_address_lt (⟨k.val,
        hk⟩ : Fin count) bit
      rw [decide_eq_false (ne_of_lt hLt), Polynomial.coeff_zero, sturmPrefix_zero]
    · rw [ite_eq_right hk]
      have hk' : k.val = count := by have h := k.isLt; omega
      change decide (k.val * W q + bit.val = count * W q) =
        polynomialPrefixBits (radixWordPolynomial base (1 : Coeff vars)) bit
      have hb : decide (count * W q + bit.val = count * W q) = decide (bit.val = 0) :=
        decide_eq_decide.mpr (by omega)
      rw [hk', hb, sturmPrefix_one]
  · rw [ite_eq_right hz]
    have hrow : row = p.remainder r m n := ite_eq_right hz
    rw [hrow]
    by_cases hn : m < n
    · rw [ite_eq_left hn, SymbolicSturmRow.remainder, ite_eq_left hn]
      by_cases hk : k.val < count
      · simp only [hk, ite_true, AddressedGate.eval]
        exact hOriginal.1 ⟨k.val, hk⟩ bit
      · simp only [hk, ite_false, AddressedGate.eval]
        exact hOriginal.2 bit
    · rw [ite_eq_right hn, AddressedGate.eval]
      let h := hDifference (Nat.le_of_not_gt hn)
      by_cases hk : k.val < count
      · rw [ite_eq_left hk]
        simpa only [SturmRowPrefixLayout.packed, Nat.zero_add] using h.1 ⟨k.val, hk⟩ bit
      · rw [ite_eq_right hk]
        have hk' : k.val = count := by have h := k.isLt; omega
        rw [hk']
        simpa only [SturmRowPrefixLayout.packed, Nat.zero_add] using h.2 bit

/-- A packed output bit is the selected numerator or denominator bit of zero for a zero dividend and
the symbolic remainder otherwise. -/
theorem sturmGuardedRemainderStage_readSlot {S : LayerSchedule}
    {q base count vars ec width m n : ℕ} {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow
      (Coeff vars)}
    (zeroDividend : Bool) (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base count (S.contents input S.depth) p)
    (hDifference : let A := sturmRemainderDifference S q count ec width m n a b
      n ≤ m → (SturmRowPrefixLayout.packed q count 0).Reads q base count (A.contents input A.depth)
        (p.remainder r m n)) (k : Fin (count + 1)) (bit : Fin (W q)) :
    let T := sturmGuardedRemainderStage S q count ec width m n zeroDividend a b
    let row := if zeroDividend then SymbolicSturmRow.ofPolynomial 0 else p.remainder r m n
    T.contents input T.depth (k.val * W q + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base
        (if k.val < count then row.numerator.coeff k.val else row.denominator)) bit := by
  intro T row
  let size := sturmPackedRowWidth q count
  let off := (sturmRowArithmetic q ⟨true, m, n, 0⟩ count ec width).width
  let original := size + (size + (size + (size + off)))
  let A := sturmRemainderDifference S q count ec width m n a b
  let i : Fin size := ⟨k.val * W q + bit.val, block_address_lt k bit⟩
  let gate := sturmRemainderGuardGate q count m n original zeroDividend a
  have h := sturmPackedOutput_read A size original S.width gate input i
  change T.contents input T.depth i.val = _ at h
  have hOld : a.Reads q base count (fun k => A.contents input A.depth (original + k)) p := by
    rw [funext (sturmRemainderDifference_retained S q count ec width m n a b input)]
    exact ha
  exact h.trans (sturmRemainderGuardSlot zeroDividend k bit hOld hDifference)

/-- The guarded output layout reads zero for a zero dividend and the exact symbolic remainder
otherwise. -/
theorem sturmGuardedRemainderStage_reads {S : LayerSchedule}
    {q base count vars ec width m n : ℕ} {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow
      (Coeff vars)}
    (zeroDividend : Bool) (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base count (S.contents input S.depth) p)
    (hDifference : let A := sturmRemainderDifference S q count ec width m n a b
      n ≤ m → (SturmRowPrefixLayout.packed q count 0).Reads q base count (A.contents input A.depth)
        (p.remainder r m n)) :
    let T := sturmGuardedRemainderStage S q count ec width m n zeroDividend a b
    (SturmRowPrefixLayout.packed q count 0).Reads q base count (T.contents input T.depth)
      (if zeroDividend then SymbolicSturmRow.ofPolynomial 0 else p.remainder r m n) := by
  intro T
  constructor
  · intro k bit
    simpa only [SturmRowPrefixLayout.packed, Nat.zero_add, Fin.val_castSucc, ite_eq_left
      k.isLt] using
      sturmGuardedRemainderStage_readSlot zeroDividend input ha hDifference k.castSucc bit
  · intro bit
    simpa only [SturmRowPrefixLayout.packed, Nat.zero_add, Fin.val_last, Nat.lt_irrefl,
      ite_false] using
      sturmGuardedRemainderStage_readSlot zeroDividend input ha hDifference (Fin.last count) bit

/-- The guarded remainder stage copies the original source frame behind its packed result. -/
theorem sturmGuardedRemainderStage_retained (S : LayerSchedule) (q count ec width m n : ℕ)
    (zeroDividend : Bool) (a b : SturmRowPrefixLayout) (input : Fin S.literalCount → Bool) (k : ℕ) :
    let T := sturmGuardedRemainderStage S q count ec width m n zeroDividend a b
    T.contents input T.depth (sturmPackedRowWidth q count + k) = S.contents input S.depth k := by
  intro T
  let size := sturmPackedRowWidth q count
  let off := (sturmRowArithmetic q ⟨true, m, n, 0⟩ count ec width).width
  let original := size + (size + (size + (size + off)))
  let A := sturmRemainderDifference S q count ec width m n a b
  let gate := sturmRemainderGuardGate q count m n original zeroDividend a
  have h := sturmPackedOutput_keep A size original S.width gate input k
  change T.contents input T.depth (size + k) = _ at h
  rw [h]
  by_cases hi : k < S.width
  · rw [ite_eq_left hi]
    exact sturmRemainderDifference_retained S q count ec width m n a b input k
  · rw [ite_eq_right hi]
    exact (contents_zero_outside S input S.depth k hi).symm

end RelativizedClasses
