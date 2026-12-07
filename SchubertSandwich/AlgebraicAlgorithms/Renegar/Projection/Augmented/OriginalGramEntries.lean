import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedLayout
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.SylvesterGramPencilBankCompose

/-! # Route the Sylvester matrix coefficients for the original projection tests -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

private abbrev Prefix (q : ℕ) := 2 ^ q * 2 ^ q
private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

/-- One entry uses the shifted coefficient of the test or parameter polynomial. -/
def originalGramEntryGate (m n : ℕ) (a b : SturmRowPrefixLayout) (row col bit : ℕ)
    : AddressedGate :=
  if col < m then
    if col ≤ row ∧ row ≤ col + n then .copy (b.numerator + (row - col) * b.stride + bit)
    else .constant false
  else
    let i := col - m
    if i ≤ row ∧ row ≤ i + m then .copy (a.numerator + (row - i) * a.stride + bit)
    else .constant false

/-- A bit of an original Sylvester entry is polynomial-time addressable from the two packed row
layouts. -/
theorem originalGramEntryGate_directory {m n row col bit : List Bool → ℕ}
    {a b : List Bool → SturmRowPrefixLayout}
    (hm : DirectoryNat m) (hn : DirectoryNat n)
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b)
    (hr : DirectoryNat row) (hc : DirectoryNat col) (hi : DirectoryNat bit) :
    DirectoryGate (fun x => originalGramEntryGate (m x) (n x) (a x) (b x) (row x) (col x)
      (bit x)) := by
  let i := hc.sub hm
  exact .branch (hc.lt hm)
    (.branch ((hc.le hr).and (hr.le (hc.add hn)))
      (.copy ((hb.numerator.add ((hr.sub hc).mul hb.stride)).add hi)) (.constant false))
    (.branch ((i.le hr).and (hr.le (i.add hm)))
      (.copy ((ha.numerator.add ((hr.sub i).mul ha.stride)).add hi)) (.constant false))

/-- The address test agrees with the entries in Mathlib's Sylvester convention. -/
theorem originalGramEntryGate_read {q vars base count m n : ℕ} {a b : SturmRowPrefixLayout}
    {read : ℕ → Bool} {p g : SymbolicSturmRow (Coeff vars)}
    (ha : a.Reads q base count read p) (hb : b.Reads q base count read g)
    (hm : m < count) (hn : n < count) (row col : Fin (m + n)) (bit : Fin (Prefix q)) :
    (originalGramEntryGate m n a b row.val col.val bit.val).eval read =
      polynomialPrefixBits (radixWordPolynomial base (p.numerator.sylvester g.numerator m n
        row col)) bit := by
  refine Fin.addCases ?_ ?_ col
  · intro j
    rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    change (originalGramEntryGate m n a b row.val j.val bit.val).eval read =
      polynomialPrefixBits (radixWordPolynomial base
        (if row.val ∈ Set.Icc j.val (j.val + n) then g.numerator.coeff (row.val - j.val)
          else 0)) bit
    rw [originalGramEntryGate, ite_eq_left j.isLt]
    by_cases h : j.val ≤ row.val ∧ row.val ≤ j.val + n
    · rw [ite_eq_left h, ite_eq_left (Set.mem_Icc.mpr h), AddressedGate.eval]
      have hk : row.val - j.val < count := (Nat.sub_le_of_le_add (by omega)).trans_lt hn
      exact hb.1 ⟨row.val - j.val, hk⟩ bit
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Set.mem_Icc.mp h')), AddressedGate.eval,
      sturmPrefix_zero]
  · intro j
    rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    change (originalGramEntryGate m n a b row.val (m + j.val) bit.val).eval read =
      polynomialPrefixBits (radixWordPolynomial base
        (if row.val ∈ Set.Icc j.val (j.val + m) then p.numerator.coeff (row.val - j.val)
          else 0)) bit
    rw [originalGramEntryGate, ite_eq_right (not_lt_of_ge (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left]
    by_cases h : j.val ≤ row.val ∧ row.val ≤ j.val + m
    · rw [ite_eq_left h, ite_eq_left (Set.mem_Icc.mpr h), AddressedGate.eval]
      have hk : row.val - j.val < count := (Nat.sub_le_of_le_add (by omega)).trans_lt hm
      exact ha.1 ⟨row.val - j.val, hk⟩ bit
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Set.mem_Icc.mp h')), AddressedGate.eval,
      sturmPrefix_zero]

end RelativizedClasses
