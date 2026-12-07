import SchubertSandwich.DyadicEvaluation.MatrixProducts
import SchubertSandwich.LinearProgramming.Words.Basic
import Mathlib.Data.List.Forall2

/-!
# Polynomial guard precision for finite matrix products

A fixed bound of 8192 covers rational polar factors. The exponential matrix-product error
budget therefore costs only a linear number of guard bits per factor and matrix dimension.
-/

namespace DyadicEvaluation

open RationalRotations Complexity LinearProgramming

/-- Working precision for product approximation, leaving one final dyadic guard bit. -/
def productPrecision (a n K : ℕ) : ℕ := a + (n + 16) * K + 1

/-- Guard precision is polynomial-time in unary output accuracy and product dimensions. -/
theorem productPrecision_unary {A N K : List Bool → ℕ}
    (hA : UnaryFn A) (hN : UnaryFn N) (hK : UnaryFn K) :
    UnaryFn fun z => productPrecision (A z) (N z) (K z) :=
  (hA.add ((hN.add (UnaryFn.const 16)).mul hK)).add (UnaryFn.const 1)

/-- The per-factor error growth is absorbed by linearly many binary guard bits. -/
theorem matrix_product_growth_le_two_pow (n : ℕ) :
    4 * (n : ℝ) * (8192 + 1) ≤ (2 : ℝ) ^ (n + 16) := by
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self : n < 2 ^ n)
  rw [pow_add]
  norm_num only [show (2 : ℝ) ^ 16 = 65536 by norm_num]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]

/-- The common product growth budget cancels against the prescribed guard precision. -/
theorem product_error_guard (a n K : ℕ) :
    (1 / 2 : ℝ) ^ productPrecision a n K * (4 * (n : ℝ) * (8192 + 1)) ^ K ≤
      (1 / 2 : ℝ) ^ (a + 1) := by
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) * (8192 + 1))
    (matrix_product_growth_le_two_pow n) K
  have hcancel : (1 / 2 : ℝ) ^ ((n + 16) * K) * ((2 : ℝ) ^ (n + 16)) ^ K = 1 := by
    calc
      _ = (((1 / 2 : ℝ) ^ (n + 16)) * (2 : ℝ) ^ (n + 16)) ^ K := by
        rw [mul_pow, pow_mul]
      _ = (((1 / 2 : ℝ) * 2) ^ (n + 16)) ^ K :=
        congrArg (fun v : ℝ => v ^ K) (mul_pow (1 / 2 : ℝ) 2 (n + 16)).symm
      _ = 1 := by norm_num
  calc
    _ ≤ (1 / 2 : ℝ) ^ productPrecision a n K * ((2 : ℝ) ^ (n + 16)) ^ K :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (1 / 2 : ℝ) ^ (a + 1) := by
      rw [show productPrecision a n K = (a + 1) + (n + 16) * K by
        unfold productPrecision; omega, pow_add, mul_assoc, hcancel, mul_one]

/-- Uniform factor approximations at guard precision give binary product-jet accuracy. -/
theorem matrixJetProduct_close_binary {ι : Type*} {n : ℕ}
    {approx exact : List (SecondJet ι (Matrix (Fin n) (Fin n) ℝ))} (a : ℕ)
    (hrel : List.Forall₂ (fun x y => MatrixJetClose x y
      ((1 / 2 : ℝ) ^ productPrecision a n approx.length)) approx exact)
    (ha : ∀ x ∈ approx, MatrixJetBound x 8192)
    (hb : ∀ y ∈ exact, MatrixJetBound y 8192) :
    MatrixJetClose (jetProduct approx) (jetProduct exact) ((1 / 2 : ℝ) ^ (a + 1)) := by
  have h := matrixJetProduct_close (by norm_num : (0 : ℝ) ≤ 8192)
    (by positivity) hrel ha hb
  exact h.mono (by simpa only [Fintype.card_fin] using product_error_guard a n approx.length)

/-- Guarded factor errors and rational bounds certify a finite stream without exact bounds. -/
theorem matrixJetProduct_close_binary_stream {ι : Type*} {n : ℕ}
    (approx exact : ℕ → SecondJet ι (Matrix (Fin n) (Fin n) ℝ)) (a K : ℕ)
    (hclose : ∀ i < K, MatrixJetClose (approx i) (exact i)
      ((1 / 2 : ℝ) ^ productPrecision a n K))
    (ha : ∀ i < K, MatrixJetBound (approx i) 4160) :
    MatrixJetClose (jetProduct ((List.range K).reverse.map approx))
      (jetProduct ((List.range K).reverse.map exact)) ((1 / 2 : ℝ) ^ (a + 1)) := by
  have hindex (i : ℕ) (hi : i ∈ (List.range K).reverse) : i < K := by simpa using hi
  have hb : ∀ i < K, MatrixJetBound (exact i) 8192 := by
    intro i hi
    have h := (hclose i hi).symm.bound (ha i hi)
    have hpow : (1 / 2 : ℝ) ^ productPrecision a n K ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    exact h.mono (by linarith)
  have hrel : List.Forall₂ (fun x y => MatrixJetClose x y
      ((1 / 2 : ℝ) ^ productPrecision a n K))
      ((List.range K).reverse.map approx) ((List.range K).reverse.map exact) := by
    simpa only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] using
      (fun i hi => hclose i (hindex i hi))
  apply matrixJetProduct_close_binary a
  · simpa only [List.length_map, List.length_reverse, List.length_range] using hrel
  · intro b hbmem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hbmem
    exact (ha i (hindex i hi)).mono (by norm_num)
  · intro b hbmem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hbmem
    exact hb i (hindex i hi)

end DyadicEvaluation
