import SchubertSandwich.Paper.DyadicMapPrograms
import SchubertSandwich.Encodings.UnaryBounds

/-!
# Polynomial input and output lengths for general dyadic jet programs

The exact wire length is linear in its ordinary fields. Permutation triples and
signed coordinate vectors have polynomial encoding length in dimension and coordinate bit
length. FP then supplies one global polynomial output bound for all six scalar programs.
-/

noncomputable section

namespace Sandwich

open Encodings Complexity DyadicEvaluation

/-- The shared general-dyadic wire has an exact linear field-length formula. -/
theorem dyadicEvaluationCode_length (triple : List Bool) (exponent accuracy : ℕ)
    (point : List Bool) (component row col : ℕ) :
    (dyadicEvaluationCode triple exponent accuracy point component row col).length =
      2 * triple.length + 2 * exponent + 2 * accuracy + 2 * point.length +
        2 * component + 2 * row + col + 12 := by
  simp only [dyadicEvaluationCode, pair_length, unaryList, List.length_replicate]
  omega

/-- Permutation lists have a uniform polynomial triple-encoding length. -/
theorem permutationTriple_code_length_le {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    (encodeTriple (List.ofFn (fun i => (u i).val)) (List.ofFn (fun i => (v i).val))
      (List.ofFn (fun i => (w i).val))).length ≤ 3 * n * (4 * n + 2) + 8 := by
  have hperm (σ : Equiv.Perm (Fin n)) :
      (DataEncode.bitstringEncode (List.ofFn (fun i => (σ i).val))).length ≤
        n * (4 * n + 2) + 2 := by
    apply (length_bitstringEncode_list_le _ (4 * n + 2) ?_).trans_eq
      (by rw [List.length_ofFn])
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have hsize : Nat.size (σ i).val ≤ n :=
      Nat.size_le.mpr ((σ i).isLt.trans (Nat.lt_two_pow_self))
    exact (length_le_size_mul_four (σ i).val).trans (by omega)
  have hu := hperm u
  have hv := hperm v
  have hw := hperm w
  rw [encodeTriple, length_bitstringEncode_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  nlinarith

/-- Every finite value, first or second query has polynomial wire length in the data. -/
theorem dyadicEvaluationCode_finite_length_le {n d : ℕ} (u v w : Equiv.Perm (Fin n))
    (exponent accuracy L : ℕ) (p : Fin d → ℤ) (hp : ∀ i, (p i).natAbs < 2 ^ L)
    (order : Fin 3) (r s : Fin d) (row col : Fin n) :
    (dyadicEvaluationCode
      (encodeTriple (List.ofFn (fun i => (u i).val)) (List.ofFn (fun i => (v i).val))
        (List.ofFn (fun i => (w i).val))) exponent accuracy
      (DataEncode.bitstringEncode (List.ofFn p)) (finiteJetComponentCode d order r s)
      row.val col.val).length ≤
        2 * (3 * n * (4 * n + 2) + 8) + 2 * exponent + 2 * accuracy +
          2 * (d * (4 * L + 8) + 2) + 2 * (1 + d + d * d) + 3 * n + 12 := by
  rw [dyadicEvaluationCode_length]
  have htriple := permutationTriple_code_length_le u v w
  have hpoint := length_integer_ofFn_encode_le L p hp
  have hcomponent := finiteJetComponentCode_lt d order r s
  have hrow := row.isLt
  have hcol := col.isLt
  omega

/-- All rational output programs have one common polynomial raw-input length bound. -/
theorem dyadicPrograms_output_power_bound : ∃ C k : ℕ, ∀ z : List Bool,
    (dyadicEvaluationProgram false false z).length +
      (dyadicEvaluationProgram false true z).length +
      (dyadicEvaluationProgram true false z).length +
      (dyadicEvaluationProgram true true z).length +
      (dyadicCoordinateProgram z).length + (dyadicMarkerProgram z).length ≤
        C * (z.length + 1) ^ k := by
  have h₀ := UnaryFn.length (dyadicEvaluationProgram_mem_FP false false)
  have h₁ := UnaryFn.length (dyadicEvaluationProgram_mem_FP false true)
  have h₂ := UnaryFn.length (dyadicEvaluationProgram_mem_FP true false)
  have h₃ := UnaryFn.length (dyadicEvaluationProgram_mem_FP true true)
  have hF := UnaryFn.length dyadicCoordinateProgram_mem_FP
  have hp := UnaryFn.length dyadicMarkerProgram_mem_FP
  exact unaryFn_power_bound (((((h₀.add h₁).add h₂).add h₃).add hF).add hp)

end Sandwich
