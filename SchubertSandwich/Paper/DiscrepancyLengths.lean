import SchubertSandwich.Paper.CompressionLengthFP
import SchubertSandwich.Encodings.UnaryBounds

/-! # A common polynomial bound for discrepancy parameters

The rank and accuracy are unary parameters. Their polynomial-time unary computations
bound the source exponent, complete description, seed and witness by one polynomial.
-/

namespace Sandwich

open Complexity Encodings

/-- One polynomial in rank plus accuracy bounds every precision and bit length of the decoder. -/
theorem discrepancyParameters_power_bound :
    ∃ C exponent : ℕ, ∀ n s : ℕ,
      sourcePrecision n s + shortSeedBits n (sourcePrecision n s) +
        seedLength n s + witnessLength n s ≤ C * (n + s + 1) ^ exponent := by
  let N : List Bool → ℕ := fun z => (pairFst z).length
  let S : List Bool → ℕ := fun z => (pairSnd z).length
  have hN : UnaryFn N := UnaryFn.length pairFst_mem_FP
  have hS : UnaryFn S := UnaryFn.length pairSnd_mem_FP
  have hp := sourcePrecision_unary hN hS
  have hsum := ((hp.add (shortSeedBits_unary hN hp)).add (seedLength_unary hN hS)).add
    (witnessLength_unary hN hS)
  obtain ⟨C, exponent, hbound⟩ := unaryFn_power_bound hsum
  refine ⟨C * 3 ^ exponent, exponent, fun n s => ?_⟩
  let code := pair (List.replicate n true) (List.replicate s true)
  have hsize : code.length + 1 ≤ 3 * (n + s + 1) := by
    simp only [code, pair_length, List.length_replicate]
    omega
  have h := hbound code
  simp only [N, S, code, pairFst_pair, pairSnd_pair, List.length_replicate] at h
  calc
    _ ≤ C * (code.length + 1) ^ exponent := h
    _ ≤ C * (3 * (n + s + 1)) ^ exponent :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left hsize exponent)
    _ = _ := by rw [mul_pow]; ring

end Sandwich
