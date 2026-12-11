import SchubertSandwich.StrongHardness.IsolatingDecoderPrinter
import SchubertSandwich.RelativizedClasses.TimedOracleSeparateAdvice

/-! # The isolating decoder

Given the unary length `L` and the advice `(n, p, a mod p)`, a fixed deterministic SAT-oracle
machine prints the word `a` in time polynomial in `L`, provided `a` is the unique certified word
of length `L` at rank `n` with that residue. For each coordinate it asks one fixed NP language
whether some certified word with the given residue has a one there.

The conclusion uses `PrintsWithin`, which is by definition `∃ steps ≤ bound, PrintsAt …`. It
therefore contradicts `¬ M.PrintsAt SAT.language (List.replicate L true) advice word steps` for
the witnessing `steps`, which is at most the stated bound. Reading the advice costs time linear
in its length, so the modulus is assumed to have at most linearly many bits in `L`.
-/

noncomputable section

namespace StrongHardness

open Complexity RelativizedClasses

private theorem pairSnd_pairSnd_mem_FP : (fun z => pairSnd (pairSnd z)) ∈ FP :=
  mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP

/-- A fixed SAT-oracle machine prints any word whose coordinates are read off by the isolation
queries of the unary length and the advice, in time polynomial in the length and the advice. -/
theorem exists_isolatingPrinter {check : List Bool → Bool}
    (hcheck : (fun x => [check x]) ∈ FP) (certLength : Polynomial ℕ) :
    ∃ (k : ℕ) (M : TimedOracleMachine k) (C e : ℕ),
      ∀ (L : ℕ) (advice word : List Bool), 0 < L → word.length = L →
        (∀ i < L, decoderQueryAt (pair (List.replicate L true) advice) i ∈
          isolationQueryLanguage check certLength ↔ word[i]? = some true) →
        M.PrintsWithin SAT.language (List.replicate L true) advice word
          (C * (L + advice.length + 1) ^ e) := by
  obtain ⟨C₀, e₀, l, inner, hinner⟩ := isolatingPassPrinter hcheck certLength
  obtain ⟨_, ext, g, hext⟩ := mem_FP_iff_computesInTime_polynomial.mp pairSnd_pairSnd_mem_FP
  obtain ⟨e, he⟩ : ∃ e, e = max (max e₀ g.natDegree) 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 4 * (C₀ * 3 ^ e₀) + 2 * (g.eval 1 * 11 ^ g.natDegree) + 120 :=
    ⟨_, rfl⟩
  refine ⟨_, (inner.postcomposePlain ext).onSeparateAdvice, C, e,
    fun L advice word hL hw hbits => ?_⟩
  obtain ⟨raw, hraw⟩ : ∃ raw, raw = pair (List.replicate L true) advice := ⟨_, rfl⟩
  have hrawlen : raw.length = 2 * L + 2 + advice.length := by
    rw [hraw, pair_length, List.length_replicate]
  have hinput : decoderInputLength raw = word.length := by
    rw [hraw, decoderInputLength, pairFst_pair, List.length_replicate, hw]
  have hq (i : ℕ) (hi : i < word.length) :
      decoderQueryAt raw i ∈ isolationQueryLanguage check certLength ↔ word[i] = true := by
    rw [hraw, hbits i (hw ▸ hi), List.getElem?_eq_getElem hi, Option.some.injEq]
  have h1 := hinner raw word (hw ▸ hL) hinput hq
  have h2 := TimedOracleMachine.postcomposePlain_printsWithin SAT.language h1 hext
  have hmid : pairSnd (pairSnd (decoderState true raw word)) = word := by
    simp [decoderState]
  rw [hmid, hraw] at h2
  have h3 := TimedOracleMachine.onSeparateAdvice_printsWithin SAT.language h2
  rw [← hraw] at h3
  obtain ⟨t, ht, hrun⟩ := h3
  refine ⟨t, ht.trans ?_, hrun⟩
  obtain ⟨N, hN⟩ : ∃ N, N = L + advice.length := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = (N + 1) ^ e := ⟨_, rfl⟩
  have hpowF (a : ℕ) (ha : a ≤ e) : (N + 1) ^ a ≤ F := by
    rw [hF]
    exact Nat.pow_le_pow_right (Nat.succ_pos N) ha
  have hNF : N + 1 ≤ F := by
    have h := hpowF 1 (by omega)
    rwa [pow_one] at h
  have hmidlen : (decoderState true raw word).length ≤ 10 * (N + 1) ^ 1 := by
    simp only [decoderState, pair_length, List.length_cons, List.length_nil, pow_one]
    omega
  have hg : g.eval (decoderState true raw word).length ≤ g.eval 1 * 11 ^ g.natDegree * F := by
    have h := natPolynomial_eval_le_of_le g hmidlen
    rw [Nat.one_mul] at h
    exact h.trans (Nat.mul_le_mul_left _ (hpowF _ (by omega)))
  have htg : C₀ * (raw.length + 1) ^ e₀ ≤ C₀ * 3 ^ e₀ * F := by
    have hlen : raw.length + 1 ≤ 3 * (N + 1) := by omega
    calc
      _ ≤ C₀ * (3 * (N + 1)) ^ e₀ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen _)
      _ = C₀ * 3 ^ e₀ * (N + 1) ^ e₀ := by rw [mul_pow, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (hpowF _ (by omega))
  have hml : (decoderState true raw word).length ≤ 10 * F := by
    rw [pow_one] at hmidlen
    omega
  rw [List.length_replicate, ← hN, ← hF, hC, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 4,
    Nat.mul_assoc 2]
  omega

/-- A fixed SAT-oracle machine recovers the unique certified word of length `L` at rank `n` in a
given residue class from the unary length and the advice `(n, p, a mod p)`, in time polynomial
in `L`, provided the modulus has at most `B * (L + 1)` bits. -/
theorem exists_isolatingDecoder {check : List Bool → Bool}
    (hcheck : (fun x => [check x]) ∈ FP) (certLength : Polynomial ℕ) (B : ℕ) :
    ∃ (k : ℕ) (M : TimedOracleMachine k) (C e : ℕ),
      ∀ (n L p : ℕ) (w : List Bool), 2 ≤ n → n ≤ L → 0 < p → p < 2 ^ (B * (L + 1)) →
        CertifiedWord check certLength n L w →
        (∀ w', CertifiedWord check certLength n L w' →
          wordValue w' % p = wordValue w % p → w' = w) →
        M.PrintsWithin SAT.language (List.replicate L true) (decoderAdvice n p (wordValue w % p))
          w (C * (L + 1) ^ e) := by
  obtain ⟨k, M, C₁, e, hM⟩ := exists_isolatingPrinter hcheck certLength
  refine ⟨k, M, C₁ * (4 * B + 10) ^ e, e,
    fun n L p w hn hnL _ hp hw huniq => ?_⟩
  have hwl : w.length = L := hw.1
  have hbits (i : ℕ) (hi : i < L) :
      decoderQueryAt (pair (List.replicate L true) (decoderAdvice n p (wordValue w % p))) i ∈
        isolationQueryLanguage check certLength ↔ w[i]? = some true := by
    have hi' : i < w.length := hwl ▸ hi
    rw [decoderQueryAt_advice hnL, isolationQuery_mem_iff_bit hw huniq hi',
      List.getElem?_eq_getElem hi', Option.some.injEq]
  obtain ⟨t, ht, hrun⟩ := hM L _ w (by omega) hwl hbits
  refine ⟨t, ht.trans ?_, hrun⟩
  have hadv := decoderAdvice_length n p (wordValue w % p)
  have hsn : Nat.size n ≤ L := (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans hnL
  have hsp : Nat.size p ≤ B * (L + 1) := Nat.size_le.mpr hp
  have hsr : Nat.size (wordValue w % p) ≤ L := by
    apply Nat.size_le.mpr
    have h := wordValue_lt w
    rw [hwl] at h
    exact (Nat.mod_le _ _).trans_lt h
  have hsum : L + (decoderAdvice n p (wordValue w % p)).length + 1 ≤ (4 * B + 10) * (L + 1) := by
    have hB : 4 * (B * (L + 1)) = 4 * B * (L + 1) := by ring
    rw [Nat.add_mul]
    omega
  calc
    _ ≤ C₁ * ((4 * B + 10) * (L + 1)) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum _)
    _ = _ := by rw [mul_pow, Nat.mul_assoc]

end StrongHardness
