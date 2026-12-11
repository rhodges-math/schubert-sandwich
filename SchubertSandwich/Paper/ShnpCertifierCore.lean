import SchubertSandwich.Paper.ShnpCertificateComplete
import SchubertSandwich.Paper.ShnpCheckAccepts
import SchubertSandwich.Paper.PermutationCodes

/-! # Completeness and soundness of the certificate check for a fixed triple code

For a balanced triple code `z` of rank `n = inputDimension z ≥ 2`, a table `a` of length `L` and
the tolerance `τ = 2⁻ᵀ`, `T = b(n) · 4d(L + 2)` (which is the encoded radius
`encodedTargetRadius (b n) d L`):

* if a value of `conditionalExceptionalValues z (τ / 4)` lies within `τ / 4` of the target
  `t(a)`, then the check accepts `pair z bits` for grid fields `bits` of length `d (q + 1)`
  (`Sandwich.shnp_complete_code`);
* if the check accepts an input with word `List.ofFn a`, then its triple code is balanced of the
  input rank and a value of `conditionalExceptionalValues z τ` lies within `τ` of `t(a)`
  (`Sandwich.shnp_sound_code`).

The serialized triple of rank `n` has length at most `3n(4n + 2) + 8`
(`Sandwich.length_encodeTriple_ofFn_le`).
-/

noncomputable section

namespace Sandwich

open Complexity ConditionalCounting Encodings LinearProgramming RelativizedClasses
  Schubert.FinPermutation

/-- The tolerance of the check is the encoded exclusion radius. -/
theorem encodedTargetRadius_eq_shnpTol (b : Polynomial ℕ) (z : List Bool) (L : ℕ) :
    encodedTargetRadius (b.eval (inputDimension z)) (coordinateDimension (inputDimension z)) L =
      ((2 : ℝ) ^ shnpTol b z L)⁻¹ := by
  rw [encodedTargetRadius_binary, shnpTol, targetRadiusExponent]
  generalize b.eval (inputDimension z) = B
  generalize coordinateDimension (inputDimension z) = D
  rw [show 4 * B * D * (L + 2) = B * (4 * D * (L + 2)) by ring]

/-- The fields of a certificate input. -/
theorem certificateTuple_fields (n L : ℕ) (w c : List Bool) :
    shnpRank (StrongHardness.certificateTuple n L w c) = n ∧
      shnpLength (StrongHardness.certificateTuple n L w c) = L ∧
      shnpWord (StrongHardness.certificateTuple n L w c) = w ∧
      shnpTriple (StrongHardness.certificateTuple n L w c) = pairFst c ∧
      shnpBits (StrongHardness.certificateTuple n L w c) = pairSnd c := by
  simp [StrongHardness.certificateTuple, shnpRank, shnpLength, shnpWord, shnpTriple, shnpBits,
    pairFst_pair, pairSnd_pair]

/-- **Completeness for a fixed triple code.** -/
theorem shnp_complete_code (b : Polynomial ℕ) (z : List Bool) (hz : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (h2 : 2 ≤ inputDimension z) (L : ℕ) (a : Fin L → Bool)
    (h : ∃ y ∈ conditionalExceptionalValues z hz hb (((2 : ℝ) ^ shnpTol b z L)⁻¹ / 4),
      ‖y - targetFromBits (b.eval (inputDimension z)) a‖ ≤ ((2 : ℝ) ^ shnpTol b z L)⁻¹ / 4) :
    ∃ bits : List Bool, bits.length = coordinateDimension (inputDimension z) *
        (shnpGridExponent (coordinateDimension (inputDimension z)) (shnpTol b z L) + 1) ∧
      ShnpAccepts b (shnpTuple z L a bits) := by
  obtain ⟨y, hy, hyt⟩ := h
  obtain ⟨k, hk⟩ := shnpPasses_complete z hz hb (by omega) _ _ y hy hyt
  have hle : ∀ i, k i ≤ 2 ^ shnpGridExponent (coordinateDimension (inputDimension z))
      (shnpTol b z L) := hk.1
  let values : Fin (coordinateDimension (inputDimension z)) →
      Fin (2 ^ (shnpGridExponent (coordinateDimension (inputDimension z)) (shnpTol b z L) + 1)) :=
    fun i => ⟨k i, (hle i).trans_lt (by rw [pow_succ]; have := Nat.one_le_two_pow (n :=
      shnpGridExponent (coordinateDimension (inputDimension z)) (shnpTol b z L)); omega)⟩
  refine ⟨fixedFieldsBits _ _ values, length_fixedFieldsBits _ _ _, ?_⟩
  have hgrid : shnpGridPoint b z L (fixedFieldsBits _ _ values) = k := by
    funext i
    have h := congrArg Fin.val (congrFun (fixedFields_fixedFieldsBits _ _ values) i)
    rw [fixedFields_val] at h
    exact h
  rw [shnpAccepts_shnpTuple_iff, hgrid]
  exact ⟨hz, hb, h2, hk⟩

/-- **Soundness for a fixed triple code.** -/
theorem shnp_sound_code (b : Polynomial ℕ) {x : List Bool} {L : ℕ} {a : Fin L → Bool}
    (hl : shnpLength x = L) (hw : shnpWord x = List.ofFn a) (h : ShnpAccepts b x) :
    ∃ (hz : ValidPermutationTriple (shnpTriple x)) (hb : inputIsBalanced (shnpTriple x)),
      inputDimension (shnpTriple x) = shnpRank x ∧
      ∃ y ∈ conditionalExceptionalValues (shnpTriple x) hz hb
          ((2 : ℝ) ^ shnpTol b (shnpTriple x) L)⁻¹,
        ‖y - targetFromBits (b.eval (inputDimension (shnpTriple x))) a‖ ≤
          ((2 : ℝ) ^ shnpTol b (shnpTriple x) L)⁻¹ := by
  have hr : inputDimension (shnpTriple x) = shnpRank x := h.2.2.1
  obtain ⟨hz, hb, h2, hpass⟩ := (shnpAccepts_iff b hr.symm hl hw rfl rfl).mp h
  exact ⟨hz, hb, hr, shnpPasses_sound _ hz hb (by omega) _ _ _ hpass⟩

/-- Entries below `n` have serializations of length at most `4n + 2`. -/
theorem sum_length_bitstringEncode_le {n : ℕ} (l : List ℕ) (hl : ∀ x ∈ l, x < n) :
    (l.map fun x => (DataEncode.bitstringEncode x).length).sum ≤ l.length * (4 * n + 2) := by
  have h := List.sum_le_length_nsmul (l.map fun x => (DataEncode.bitstringEncode x).length)
    (4 * n + 2) (by
      intro m hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      have hs : Nat.size x ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
      have := length_le_size_mul_four x
      have := hl x hx
      omega)
  simpa using h

/-- A serialized triple of rank `n` has length at most `3n(4n + 2) + 8`. -/
theorem length_encodeTriple_ofFn_le {n : ℕ} (f : Fin 3 → Equiv.Perm (Fin n)) :
    (encodeTriple (List.ofFn fun i => (f 0 i).val) (List.ofFn fun i => (f 1 i).val)
      (List.ofFn fun i => (f 2 i).val)).length ≤ 3 * n * (4 * n + 2) + 8 := by
  rw [length_encodeTriple]
  have h := sum_length_bitstringEncode_le (n := n) ((List.ofFn fun i => (f 0 i).val) ++
    (List.ofFn fun i => (f 1 i).val) ++ (List.ofFn fun i => (f 2 i).val)) (by
      intro x hx
      simp only [List.mem_append, List.mem_ofFn] at hx
      rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;> exact Fin.isLt _)
  simp only [List.length_append, List.length_ofFn] at h
  have h3 : (n + n + n) * (4 * n + 2) = 3 * n * (4 * n + 2) := by ring
  omega

end Sandwich
