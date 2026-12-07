import SchubertSandwich.Paper.ConditionalDecoder.TargetDecoderAdvice
import SchubertSandwich.Encodings.NaturalBits
import SchubertSandwich.Encodings.PermutationCodeFP
import SchubertSandwich.Encodings.PermutationCodeCorrectness

/-! # Split the computed fixed-prefix record and convert its permutation fields -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- The prefix contains the fully described chart and a free binary address. -/
def targetDecoderMachineWord (rank length : ℕ) (advice address : List Bool) : List Bool :=
  pair (unaryList rank) (pair length.bits (pair advice address))

/-- The rank ruler is short independently of the binary table length. -/
def targetMachineRank (x : List Bool) : ℕ := (pairFst x).length

/-- The input's table length remains a binary word. -/
def targetMachineLengthWord (x : List Bool) : List Bool := pairFst (pairSnd x)

/-- The address is the sole variable part of the input to the decoder circuit. -/
def targetMachineAddressWord (x : List Bool) : List Bool := pairSnd (pairSnd (pairSnd x))

/-- Read the paper's four compact data fields from their delimited wrapper. -/
def targetMachineAdviceWord (x : List Bool) : List Bool := pairFst (pairSnd (pairSnd x))

/-- Convert the fixed-width permutation fields for the existing canonical sorting parser. -/
def targetMachineChartSource (x : List Bool) : List Bool :=
  let advice := targetMachineAdviceWord x
  pair (paperTripleToInternal (fixedPermutationCode (targetMachineRank x) (pairFst advice)))
    (pairFst (pairSnd advice))

/-- The rank is polynomially bounded in the computed physical request length. -/
theorem targetMachineRank_unary : UnaryFn targetMachineRank := UnaryFn.length pairFst_mem_FP

/-- Reading the encoded table length requires two fixed delimiters. -/
theorem targetMachineLengthWord_mem_FP : targetMachineLengthWord ∈ FP := mem_FP_comp pairSnd_mem_FP
    pairFst_mem_FP

/-- The advice is a prefix field, independent of the address. -/
theorem targetMachineAdviceWord_mem_FP : targetMachineAdviceWord ∈ FP :=
  mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairFst_mem_FP

/-- The chart source packet can be computed in polynomial time from the query. -/
theorem targetMachineChartSource_mem_FP : targetMachineChartSource ∈ FP := by
  have advice := targetMachineAdviceWord_mem_FP
  have triple := fixedPermutationCode_mem_FP targetMachineRank_unary (mem_FP_comp advice
    pairFst_mem_FP)
  have internal := mem_FP_comp (g := paperTripleToInternal) triple paperTripleToInternal_mem_FP
  exact mem_FP_pair internal (mem_FP_comp (mem_FP_comp advice pairSnd_mem_FP) pairFst_mem_FP)

/-- A fixed polynomial dominates the slab-size exponent and also covers the interior-box margin. -/
def targetRadixPolynomial (degree n : ℕ) : ℕ :=
  (n + 1) ^ degree + (100 * n + 4)

/-- The decoder uses the same polynomial of the rank throughout the target construction. -/
def targetMachineRadixExponent (degree : ℕ) (x : List Bool) : ℕ :=
  targetRadixPolynomial degree (targetMachineRank x)

/-- The fixed-degree radix exponent is polynomial-time in unary. -/
theorem targetMachineRadixExponent_unary (degree : ℕ) : UnaryFn (targetMachineRadixExponent
    degree) :=
  ((targetMachineRank_unary.add (UnaryFn.const 1)).pow_const degree).add
    (((UnaryFn.const 100).mul targetMachineRank_unary).add (UnaryFn.const 4))

/-- The margin required to place the encoded table in the target box follows from the linear
term. -/
theorem targetRadixPolynomial_clog_le (degree n : ℕ) :
    Nat.clog 2 (100 * n) + 4 ≤ targetRadixPolynomial degree n := by
  have h : Nat.clog 2 (100 * n) ≤ 100 * n :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 Nat.lt_two_pow_self.le
  unfold targetRadixPolynomial
  omega

/-- The other radix requirement covers the component and length constant from the slab bound. -/
theorem targetRadixPolynomial_dominates (degree n : ℕ) (C : ℝ)
    (hC : C ≤ (2 : ℝ) ^ ((n + 1) ^ degree)) :
    3 * ((2 * (n * n) : ℕ) + 1) * C ≤ (2 : ℝ) ^ targetRadixPolynomial degree n := by
  have hpow : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hsmall : 3 * (2 * (n * n) + 1) ≤ 2 ^ (100 * n + 4) := by
    calc
      _ ≤ 16 * (n + 1) ^ 2 := by nlinarith
      _ ≤ 16 * (2 ^ n) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow 2)
      _ = 2 ^ (2 * n + 4) := by rw [pow_add, Nat.mul_comm 2 n, pow_mul]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hcast : (3 : ℝ) * ((2 * (n * n) : ℕ) + 1) ≤ 2 ^ (100 * n + 4) := by
    exact_mod_cast hsmall
  rw [targetRadixPolynomial, pow_add]
  calc
    _ ≤ 3 * ((2 * (n * n) : ℕ) + 1) * (2 : ℝ) ^ ((n + 1) ^ degree) :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    _ ≤ (2 : ℝ) ^ (100 * n + 4) * (2 : ℝ) ^ ((n + 1) ^ degree) :=
      mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = _ := mul_comm _ _

/-- The exact readback used by the indexed reader, with no dependence on the free address. -/
theorem targetMachineInput_fields (rank length : ℕ) (advice address : List Bool) :
    let x := targetDecoderMachineWord rank length advice address
    targetMachineRank x = rank ∧ targetMachineLengthWord x = length.bits ∧
      targetMachineAdviceWord x = advice ∧ targetMachineAddressWord x = address := by
  simp [targetDecoderMachineWord, targetMachineRank, targetMachineLengthWord,
    targetMachineAdviceWord,
    targetMachineAddressWord, unaryList]

/-- The fixed mathematical polynomial has the same evaluated exponents as the decoder. -/
def targetRadixPolynomialNat (degree : ℕ) : Polynomial ℕ :=
  (Polynomial.X + 1) ^ degree + (100 * Polynomial.X + 4)

/-- Evaluate the fixed polynomial at the rank stored in the packet. -/
theorem targetRadixPolynomialNat_eval (degree n : ℕ) :
    (targetRadixPolynomialNat degree).eval n = targetRadixPolynomial degree n := by
  simp [targetRadixPolynomialNat, targetRadixPolynomial]

/-- The physical phase and permutation reads depend on the fixed advice fields. -/
theorem targetMachineChartSource_spec {n L : ℕ} (hn : 0 < n) (triple : Fin 3 → Equiv.Perm (Fin n))
    (c : TargetChart n)
    (m : Fin (2 * (n * n)) → Fin (targetRadiusExponent (2 * (n * n)) L + 1))
    (records : List TargetAdvanceRecord) (address : List Bool) :
    targetMachineChartSource (targetDecoderMachineWord n L (targetDecoderAdvice triple c m
      records) address) =
      pair (encodeTriple (List.ofFn fun i => (triple 0 i).val)
        (List.ofFn fun i => (triple 1 i).val) (List.ofFn fun i => (triple 2 i).val)) c.code := by
  unfold targetMachineChartSource
  obtain ⟨rank, _, ha, _⟩ := targetMachineInput_fields n L (targetDecoderAdvice triple c m
    records) address
  dsimp only
  rw [rank, ha]
  simp only [targetDecoderAdvice, pairFst_pair, pairSnd_pair]
  have external := fixedPermutationCode_bits triple []
  simp only [List.append_nil] at external
  rw [external, paperTripleToInternal_permutationCode hn triple]

end Sandwich
