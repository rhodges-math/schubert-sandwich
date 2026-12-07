import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.DenseExponentFrame
import SchubertSandwich.AlgebraicAlgorithms.Algebra.UnaryExponentDirectory

/-! # Short directory computations for monomial addresses -/

namespace RelativizedClasses.DirectoryNat

open Complexity Encodings LinearProgramming PolynomialSystems

/-- The digit at a short unary coordinate is obtained by two binary divisions. -/
theorem exponentDigit {base address i : List Bool → ℕ}
    (hb : DirectoryNat base) (haddr : DirectoryNat address) (hi : UnaryFn i) :
    DirectoryNat (fun x => address x / base x ^ i x % base x) :=
  (haddr.div (hb.powUnary hi)).mod hb

/-- The total degree of an address is a sum over its variable indices. -/
theorem exponentDegree {dimension base address : List Bool → ℕ}
    (hn : UnaryFn dimension) (hb : DirectoryNat base) (ha : DirectoryNat address) :
    DirectoryNat (fun x => exponentAddressDegree (dimension x) (base x) (address x)) := by
  let W := fun x => (address x).size + dimension x + 2
  let digit (x : List Bool) (i : ℕ) := address x / base x ^ i % base x
  have hW : UnaryFn W := (ha.size_unary.add hn).add (UnaryFn.const 2)
  have hbDigit : DirectoryNat (fun x => digit (pairFst x) (pairSnd x).length) :=
    exponentDigit (hb.comp pairFst_mem_FP) (ha.comp pairFst_mem_FP) UnaryFn.index
  have hdBound (x : List Bool) (i : ℕ) : digit x i ≤ address x :=
    (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
  have hIn : WordFn (fun x => W (pairFst x))
      (fun x => (digit (pairFst x) (pairSnd x).length : ℤ)) := by
    have h := binaryValue_wordFn (hW.comp pairFst_mem_FP) hbDigit (fun x => by
      change (digit (pairFst x) (pairSnd x).length).bits.length ≤ W (pairFst x)
      rw [Nat.size_eq_bits_len]
      exact (Nat.size_le_size (hdBound _ _)).trans (by dsimp [W]; omega))
    simpa only [Nat.fromBitsLE_bits] using h
  have hRun := WordFn.sum hW hn (f := fun x i => (digit x i : ℤ)) hIn
  have hNat (x : List Bool) (y : ℕ → ℕ) :
      (∑ i ∈ Finset.range (dimension x), (y i : ℤ)) =
        ((∑ i ∈ Finset.range (dimension x), y i : ℕ) : ℤ) := by rw [Nat.cast_sum]
  have hEq (x : List Bool) :
      (∑ i ∈ Finset.range (dimension x), (digit x i : ℤ)) =
        (exponentAddressDegree (dimension x) (base x) (address x) : ℤ) := by
    rw [hNat]
    exact congrArg (fun k : ℕ => (k : ℤ)) (Fin.sum_univ_eq_sum_range (digit x) (dimension x)).symm
  have hFits (x : List Bool) :
      Fits (W x) (exponentAddressDegree (dimension x) (base x) (address x) : ℤ) := by
    have hA : address x ≤ 2 ^ (address x).size := (Nat.size_le.mp le_rfl).le
    have hSum :
        exponentAddressDegree (dimension x) (base x) (address x) ≤ 2 ^ ((address x).size +
          dimension x) := by
      calc
        _ ≤ ∑ _ : Fin (dimension x), address x := Finset.sum_le_sum (fun i _ => hdBound x i)
        _ = dimension x * address x := by simp
        _ ≤ 2 ^ dimension x * 2 ^ (address x).size := Nat.mul_le_mul Nat.lt_two_pow_self.le hA
        _ = _ := by rw [← pow_add, Nat.add_comm]
    have hnarrow : (address x).size + dimension x < W x - 1 := by dsimp [W]; omega
    unfold Fits
    simp only [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hSum.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hnarrow)
  change (fun x => (exponentAddressDegree (dimension x) (base x) (address x)).bits) ∈ FP
  simpa only [Int.toNat_natCast] using wordFn_toNat_bits_mem_FP (hRun.of_eq hEq) hFits

end RelativizedClasses.DirectoryNat
