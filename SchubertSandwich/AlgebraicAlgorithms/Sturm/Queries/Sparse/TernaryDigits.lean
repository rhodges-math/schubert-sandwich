import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryAddress
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Exponent
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.Budget
import SchubertSandwich.AlgebraicAlgorithms.Algebra.UnaryExponentDirectory
import SchubertSandwich.PolynomialSystems.DecoderEncoding.BinaryWidth
import Mathlib.Data.Fin.Rev

/-! # Binary lookup of a coordinate-first sparse Sturm digit -/

namespace PolynomialSystems

/-- Digit at a slot counted from the most significant end of the sparse word. -/
def sparseTernaryNumericDigit (testCount count address slot : ℕ) : ℕ :=
  address / (2 * testCount + 1) ^ (count - 1 - slot) % (2 * testCount + 1)

/-- Every sparse slot digit is below the base `2 * m + 1`. -/
theorem sparseTernarySlotDigit_lt {m : ℕ} (entry : TernaryQuerySlot m) :
    sparseTernarySlotDigit entry < 2 * m + 1 := by
  rcases entry with _ | ⟨i, flag⟩
  · simp [sparseTernarySlotDigit]
  · have h := i.isLt
    cases flag <;> simp [sparseTernarySlotDigit, Bool.toNat] <;> omega

/-- Reading an indexed sparse query at a slot returns that slot's numerical digit. -/
theorem sparseTernaryNumericDigit_index {m count : ℕ} (word : Fin count → TernaryQuerySlot m)
    (i : Fin count) :
    sparseTernaryNumericDigit m count ((sparseTernaryQueryOrdinal m count).index word).val i.val =
      sparseTernarySlotDigit (word i) := by
  let base := 2 * m + 1
  let d : Fin count →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j => sparseTernarySlotDigit (word j.rev))
  have hd (j : Fin count) : d j = sparseTernarySlotDigit (word j.rev) := rfl
  have hRev (j : Fin count) : j.rev.val = count - 1 - j.val := by
    rw [Fin.val_rev]
    omega
  have hsum : radixExponent base d = ∑ j : Fin count, d j * base ^ j.val := by
    rw [radixExponent_eq_sum]
    exact Finsupp.sum_fintype d (fun j k => k * base ^ j.val) (fun _ => Nat.zero_mul _)
  have hAddress : radixExponent base d = ((sparseTernaryQueryOrdinal m count).index word).val := by
    rw [hsum, sparseTernaryQueryOrdinal_val]
    calc
      _ = ∑ j : Fin count, d j.rev * base ^ j.rev.val :=
        (Equiv.sum_comp Fin.revPerm (fun k : Fin count => d k * base ^ k.val)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hd, Fin.rev_rev, hRev]
  have hFit (j : Fin count) : d j < base := by
    rw [hd]
    exact sparseTernarySlotDigit_lt (word j.rev)
  change ((sparseTernaryQueryOrdinal m count).index word).val / base ^ (count - 1 - i.val)
    % base = _
  rw [← hAddress, ← hRev i, radixExponent_digit (by dsimp [base]; omega) d hFit i.rev, hd,
    Fin.rev_rev]

/-- The numeric digit extractor agrees with the typed inverse address. -/
theorem sparseTernaryNumericDigit_decode {m count : ℕ}
    (addr : Fin (sparseTernaryQueryOrdinal m count).size) (i : Fin count) :
    sparseTernaryNumericDigit m count addr.val i.val =
      sparseTernarySlotDigit (((sparseTernaryQueryOrdinal m count).index.symm addr) i) := by
  have h := sparseTernaryNumericDigit_index ((sparseTernaryQueryOrdinal m count).index.symm addr) i
  simpa only [Equiv.apply_symm_apply] using h

end PolynomialSystems

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The sparse Sturm support bound is computable in unary from the binary factor cap. -/
theorem sparseSturmSupport_unary {cap : List Bool → ℕ} (hc : DirectoryNat cap) :
    UnaryFn (fun x => sparseSturmSupport (cap x)) := by
  let len := ((UnaryFn.const 1).max hc.size_unary).sub (UnaryFn.const 1)
  refine ((UnaryFn.const 2).mul ((UnaryFn.const 1).max len)).of_eq fun x => ?_
  unfold sparseSturmSupport
  rw [← Nat.log2_eq_log_two]
  have h := qeBinaryWidth_eq (cap x)
  have h' : max 1 (cap x).size - 1 = (cap x).log2 := by omega
  rw [h']

/-- The size of the sparse Sturm query space is computable in polynomial time. -/
theorem sparseSturmQueryCount_directory {m cap : List Bool → ℕ}
    (hm : DirectoryNat m) (hc : DirectoryNat cap) :
    DirectoryNat (fun x => sparseSturmQueryCount (m x) (cap x)) :=
  (((DirectoryNat.constant 2).mul hm).add (.constant 1)).powUnary (sparseSturmSupport_unary hc)

/-- A slot digit can be read in polynomial time from a packed sparse query address. -/
theorem sparseTernaryNumericDigit_directory {m count address slot : List Bool → ℕ}
    (hm : DirectoryNat m) (hc : UnaryFn count) (ha : DirectoryNat address) (hi : UnaryFn slot) :
    DirectoryNat (fun x => sparseTernaryNumericDigit (m x) (count x) (address x) (slot x)) :=
  let B := ((DirectoryNat.constant 2).mul hm).add (.constant 1)
  (ha.div (B.powUnary ((hc.sub (.const 1)).sub hi))).mod B

end RelativizedClasses
