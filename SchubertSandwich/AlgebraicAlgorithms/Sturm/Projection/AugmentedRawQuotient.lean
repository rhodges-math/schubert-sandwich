import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedArithmetic

/-! # Read the unscaled triangular quotient and its clearing divisor -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

/-- The triangular circuit stores one polynomial per quotient coefficient, with its divisor last. -/
def sturmRawQuotientLayout (q : ℕ) : SturmRowPrefixLayout :=
  let stride := (densePolynomialSumBank q q).width
  ⟨0, stride, (2 ^ q - 1) * stride⟩

/-- The coefficient and denominator addresses of the raw quotient have a polynomial-time directory
from the word exponent. -/
theorem sturmRawQuotientLayout_directory {q : List Bool → ℕ} (hq : UnaryFn q) :
    SturmRowPrefixLayout.Directory (fun x => sturmRawQuotientLayout (q x)) := by
  let W := (densePolynomialSumBankDirectory hq hq).width
  exact ⟨.constant 0, W, ((DirectoryNat.twoPow hq).sub (.constant 1)).mul W⟩

/-- The unscaled quotient and the clearing divisor are the exact two values used by a remainder. -/
theorem sturmRawQuotient_reads {S : LayerSchedule} {q vars base count sampleBits m n : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base count (S.contents input S.depth) p)
    (hb : b.Reads q base count (S.contents input S.depth) r)
    (bounds : SturmPrefixArithmeticBounds q base count sampleBits ⟨true, m, n, 0⟩ p r)
    (hCount : count < 2 ^ q) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let T := sturmPrefixedRowArithmetic S q ⟨true, m, n, 0⟩ count ec width a b
    (sturmRawQuotientLayout q).Reads q base count (T.contents input T.depth)
      ⟨symbolicSturmQuotient p.numerator r.numerator m n, symbolicSturmDivisor r.numerator
        m n⟩ := by
  intro ec width T
  let N := 2 ^ q
  let t : SturmMatrixTag := ⟨true, m, n, 0⟩
  let stride := (densePolynomialSumBank q q).width
  have hN : 0 < N := Nat.two_pow_pos _
  constructor
  · intro k bit
    let j : Fin N := k.castLE hCount.le
    change T.contents input T.depth (0 + k.val * stride + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base
        ((symbolicSturmQuotient p.numerator r.numerator m n).coeff k.val)) bit
    rw [Nat.zero_add]
    have h := sturmPrefixedRowArithmetic_prefix (t := t) input ha hb bounds j bit
    have hIdx : j.val < N - 1 := by
      have hk := k.isLt
      change k.val < N - 1
      omega
    rw [sturmRowValue_quotient p.numerator r.numerator m n 0 N j.val hN (ne_of_lt hIdx)] at h
    exact h
  · intro bit
    let j : Fin N := ⟨N - 1, by omega⟩
    change T.contents input T.depth ((N - 1) * stride + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base (symbolicSturmDivisor r.numerator m n)) bit
    have h := sturmPrefixedRowArithmetic_prefix (t := t) input ha hb bounds j bit
    change _ = polynomialPrefixBits (radixWordPolynomial base
      (t.rowValue p.numerator r.numerator N (N - 1))) bit at h
    rw [sturmRowValue_denominator t p.numerator r.numerator N hN (Nat.le_of_succ_le
      bounds.order)] at h
    exact h

end RelativizedClasses
