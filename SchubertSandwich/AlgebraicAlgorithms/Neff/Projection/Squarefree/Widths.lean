import SchubertSandwich.AlgebraicAlgorithms.Algebra.GcdTreeRegisterBound
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.FixedScaleDivision
import SchubertSandwich.AlgebraicAlgorithms.Algebra.UnaryExponentDirectory

/-! # The numeric capacity of an integral multiplicity layer -/

namespace RelativizedClasses

open Complexity

/-- The common-factor coefficient height after one derivative. -/
def integerSquarefreeGcdBits (size degree bits : ℕ) : ℕ :=
  remainderNumeratorBits size (bits + degree * degree)

/-- Sizing the raw prefix follows the balanced common-factor tree used in the mathematical layer. -/
def integerMultiplicityPrefixBits (size degree bits : ℕ) : ℕ :=
  gcdTreeRegisterBits size (remainderNumeratorBits size (bits + degree * degree)) (degree.log2 + 1)

/-- The complete numerator height includes the second gcd followed by Cramer determinants. -/
def integerMultiplicityNumeratorBits (size degree bits : ℕ) : ℕ :=
  let B := integerMultiplicityPrefixBits size degree bits
  remainderDeterminantBits size (B + integerSquarefreeGcdBits size degree B)

/-- The signed exact-division circuit computes a product with the original leading coefficient. -/
def integerMultiplicityScaleBits (size degree bits : ℕ) : ℕ :=
  bits + integerMultiplicityNumeratorBits size degree bits

private theorem squarefreeLogDepth (degree : ℕ) : max 1 degree.size = degree.log2 + 1 := by
  by_cases h : degree = 0
  · subst degree
    decide
  · apply le_antisymm
    · exact max_le (Nat.succ_le_succ (Nat.zero_le _)) (Nat.size_le.mpr Nat.lt_log2_self)
    · apply Nat.succ_le_of_lt
      by_contra hn
      have hl : degree.size ≤ degree.log2 := (le_max_right _ _).trans (Nat.le_of_not_gt hn)
      exact (Nat.not_lt_of_ge (Nat.log2_self_le h)) (Nat.size_le.mp hl)

/-- The balanced tree depth has a unary representation even for a binary degree field. -/
theorem integerMultiplicityLogDepth_unary {degree : List Bool → ℕ} (hd : DirectoryNat degree) :
    UnaryFn (fun x => (degree x).log2 + 1) :=
  ((UnaryFn.const 1).max hd.size_unary).of_eq (fun x => squarefreeLogDepth (degree x))

/-- One capacity accounts for all intermediate coefficient and signed-division words. -/
def integerMultiplicityCapacity (size degree bits : ℕ) : ℕ :=
  let B := integerMultiplicityPrefixBits size degree bits
  let w := integerMultiplicityScaleBits size degree bits
  (size + 2) + (degree + 1) + (bits + degree*degree + 1) +
    (remainderDeterminantBits size (bits + degree*degree) + 1) + (B + 1) +
    (B + degree*degree + 1) + (remainderDeterminantBits size (B + degree*degree) + 1) +
    (integerSquarefreeGcdBits size degree B + 1) +
    (integerMultiplicityNumeratorBits size degree bits + 1) + fixedScaleDivisionCapacity (w+1) w

private theorem remainderDeterminantBits_directory {size bits : List Bool → ℕ}
    (hsize : DirectoryNat size) (hbits : DirectoryNat bits) :
    DirectoryNat (fun x => remainderDeterminantBits (size x) (bits x)) :=
  (hsize.add hbits).mul hsize

private theorem remainderNumeratorBits_directory {size bits : List Bool → ℕ}
    (hsize : DirectoryNat size) (hbits : DirectoryNat bits) :
    DirectoryNat (fun x => remainderNumeratorBits (size x) (bits x)) :=
  (hsize.add (remainderDeterminantBits_directory hsize hbits)).add hbits

private theorem integerMultiplicityPrefixBits_directory {size degree bits : List Bool → ℕ}
    (hs : DirectoryNat size) (hd : DirectoryNat degree) (hc : DirectoryNat bits)
    (ht : UnaryFn (fun x => (degree x).log2 + 1)) :
    DirectoryNat (fun x => integerMultiplicityPrefixBits (size x) (degree x) (bits x)) := by
  let addOne := DirectoryNat.constant 1
  let base := (DirectoryNat.constant 2).mul (hs.add addOne)
  let leaf := remainderNumeratorBits_directory hs (hc.add (hd.mul hd))
  exact (base.powUnary ht).mul ((leaf.add hs).add addOne)

/-- The exact division bound is itself a short binary integer addressed by the input shape. -/
theorem integerMultiplicityScaleBits_directory {size degree bits : List Bool → ℕ}
    (hs : DirectoryNat size) (hd : DirectoryNat degree) (hc : DirectoryNat bits)
    (ht : UnaryFn (fun x => (degree x).log2 + 1)) :
    DirectoryNat (fun x => integerMultiplicityScaleBits (size x) (degree x) (bits x)) := by
  let B := integerMultiplicityPrefixBits_directory hs hd hc ht
  let G := remainderNumeratorBits_directory hs (B.add (hd.mul hd))
  exact hc.add (remainderDeterminantBits_directory hs (B.add G))

/-- The capacity computation is polynomial-time in the binary degree and height request. -/
theorem integerMultiplicityCapacity_directory {size degree bits : List Bool → ℕ}
    (hs : DirectoryNat size) (hd : DirectoryNat degree) (hc : DirectoryNat bits)
    (ht : UnaryFn (fun x => (degree x).log2 + 1)) :
    DirectoryNat (fun x => integerMultiplicityCapacity (size x) (degree x) (bits x)) := by
  let one := DirectoryNat.constant 1
  let two := DirectoryNat.constant 2
  let three := DirectoryNat.constant 3
  let small := hc.add (hd.mul hd)
  let B := integerMultiplicityPrefixBits_directory hs hd hc ht
  let raw := B.add (hd.mul hd)
  let G := remainderNumeratorBits_directory hs raw
  let N := remainderDeterminantBits_directory hs (B.add G)
  let w := hc.add N
  let div := ((w.add (w.add one)).add ((w.add one).mul (w.add one))).add three
  exact (((((((((hs.add two).add (hd.add one)).add (small.add one)).add
    ((remainderDeterminantBits_directory hs small).add one)).add (B.add one)).add (raw.add one)).add
    ((remainderDeterminantBits_directory hs raw).add one)).add (G.add one)).add (N.add one)).add div

end RelativizedClasses
