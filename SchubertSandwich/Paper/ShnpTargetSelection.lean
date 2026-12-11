import SchubertSandwich.Paper.ShnpCertifier
import SchubertSandwich.Paper.ShnpTableBitCount
import SchubertSandwich.Paper.ShnpQuarterTarget
import SchubertSandwich.Paper.ConditionalTargetSelection
import SchubertSandwich.StrongHardness.IsolatingDecoder
import SchubertSandwich.StrongHardness.PrimeIsolation
import SchubertSandwich.StrongHardness.IsolationBounds

/-! # Regular targets under SH(NP,1)

Proposition A.1. The set `S` of certified words lies between the words whose targets are within
`τ / 4` of the exceptional values and those within `τ`, so it has at most
`2 ^ ((n + ell) ^ power + 1)` elements by Lemma 6.34. A prime of size polynomial in
`|S| * L ^ 2` isolates each element of `S`, and the isolating decoder then prints that element
with a SAT oracle from short advice. The hard word `f_L` of the polynomial case of SH(NP,1)
admits no such printer, so for large `n` its target is at distance more than `τ / 4` from the
exceptional values.
-/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses StrongHardness Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

private theorem exists_ofFn_eq {m : ℕ} (w : List Bool) (hw : w.length = m) :
    ∃ a : Fin m → Bool, List.ofFn a = w :=
  ⟨fun i => w[i.val]'(by omega), List.ext_get (by simp [hw]) fun _ _ _ => by simp⟩

/-- The advice of the isolating decoder is short. -/
private theorem advice_length_le {n ell X p r : ℕ} (hp : p < 2 ^ (X + 3 + 2 * ell))
    (hr : r < p) :
    (decoderAdvice n p r).length ≤ 4 * (n + 2 * (X + 3 + 2 * ell) + 1) := by
  have hn : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hps : Nat.size p ≤ X + 3 + 2 * ell := Nat.size_le.mpr hp
  have hrs : Nat.size r ≤ X + 3 + 2 * ell := (Nat.size_le_size hr.le).trans hps
  have := decoderAdvice_length n p r
  omega

private theorem polynomial_le_power (n ell power : ℕ) :
    4 * (n + 2 * ((n + ell) ^ power + 1 + 3 + 2 * ell) + 1) ≤
      64 * (n + ell + 1) ^ (power + 1) := by
  set Y := n + ell + 1
  have hY : 1 ≤ Y := by omega
  have hYP : Y ≤ Y ^ (power + 1) := by
    conv_lhs => rw [← pow_one Y]
    exact Nat.pow_le_pow_right hY (by omega)
  have h1 : (n + ell) ^ power ≤ Y ^ (power + 1) :=
    (Nat.pow_le_pow_left (by omega) power).trans (Nat.pow_le_pow_right hY (by omega))
  have h2 : n ≤ Y ^ (power + 1) := by omega
  have h3 : ell ≤ Y ^ (power + 1) := by omega
  have h4 : 1 ≤ Y ^ (power + 1) := Nat.one_le_pow _ _ hY
  omega

/-- Proposition A.1. Under SH(NP,1) one polynomial-time selector gives, for every rank `n ≥ 2`, a
dyadic target in the box; above a cutoff, its quarter-radius neighborhood avoids the
exceptional values of every balanced triple. -/
theorem shnpTargetSelection (h : StrongHardnessNP) : HasUniformRegularTargets := by
  classical
  obtain ⟨b, power, hb, hcard⟩ := exists_nearExceptionalWords_card
  obtain ⟨check, certLength, hcheck, hcert⟩ := exists_shnpCertifier b
  obtain ⟨k, M, C, e, hdecode⟩ := exists_isolatingDecoder hcheck certLength 3
  obtain ⟨p, q, hp, -, hwords⟩ := h.polynomialWords
  obtain ⟨word, hlen, hprint, hhard⟩ := hwords ((C + e) * q + 1) (by omega)
  obtain ⟨D, hD, cut, hadv⟩ := exists_adviceExponent 64 (power + 1) p q hp
  obtain ⟨threshold, hthr⟩ := hhard k M
  refine ⟨shnpSelect b word D, max (max cut threshold) 2, shnpSelect_mem_FP b hprint D, ?_⟩
  intro n hn
  have hell : 0 < D * Nat.clog 2 n := Nat.mul_pos hD (Nat.clog_pos (by decide) (by omega))
  have hL : 2 ≤ 2 ^ (D * Nat.clog 2 n) := Nat.pow_le_pow_right Nat.zero_lt_two hell
  obtain ⟨center, radius⟩ := targetDyadicPair_spec (d := d[n]) (b.eval n)
    (shnpTable word hlen (D * Nat.clog 2 n))
  have hτ := pow_pos (targetRadix_pos (b.eval n))
    (targetRadiusExponent d[n] (2 ^ (D * Nat.clog 2 n)))
  refine ⟨_, shnpSelect_spec b hlen hD hn (hb n hn), ?_, ?_, ?_, ?_⟩
  · rw [TargetDyadicPair.quarter_center, center]
    exact (encodedTargetInBox_spec hn hL (hb n hn) _).2.1
  · rw [TargetDyadicPair.quarter_radius, radius]
    exact div_pos hτ (by norm_num)
  · rw [TargetDyadicPair.quarter_radius, radius, encodedTargetRadius_binary]
    have h1 : ((2 : ℝ) ^ (4 * b.eval n * d[n] * (2 ^ (D * Nat.clog 2 n) + 2)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h0 : 0 ≤ ((2 : ℝ) ^ (4 * b.eval n * d[n] * (2 ^ (D * Nat.clog 2 n) + 2)))⁻¹ := by
      positivity
    linarith
  intro hcut u v w bal near
  rw [TargetDyadicPair.quarter_center, TargetDyadicPair.quarter_radius, center, radius] at near
  set ell := D * Nat.clog 2 n with hellDef
  set L := 2 ^ ell with hLdef
  set a := shnpTable word hlen ell
  have hcw : CertifiedWord check certLength n L (word L) := by
    rw [← ofFn_shnpTable word hlen ell]
    exact (hcert n ell (by omega) a).1 ⟨u, v, w, bal, near⟩
  let T : Finset (Fin L → Bool) :=
    Finset.univ.filter fun a' => CertifiedWord check certLength n L (List.ofFn a')
  let S : Finset ℕ := T.image fun a' => wordValue (List.ofFn a')
  have hT : T ⊆ nearExceptionalWords b n ell := by
    intro a' ha'
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ha'
    simp only [nearExceptionalWords, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hcert n ell (by omega) a').2 ha'
  have hScard : S.card ≤ 2 ^ ((n + ell) ^ power + 1) :=
    Finset.card_image_le.trans ((Finset.card_le_card hT).trans (hcard (by omega) hell))
  have hSlt : ∀ x ∈ S, x < 2 ^ L := by
    intro x hx
    obtain ⟨a', -, rfl⟩ := Finset.mem_image.mp hx
    simpa using wordValue_lt (List.ofFn a')
  have hmemS : ∀ w', CertifiedWord check certLength n L w' → wordValue w' ∈ S := by
    intro w' hw'
    obtain ⟨a', ha'⟩ := exists_ofFn_eq w' hw'.1
    refine Finset.mem_image.mpr ⟨a', ?_, by rw [ha']⟩
    simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and, ha'] using hw'
  have hL1 : 1 ≤ L := Nat.one_le_two_pow
  obtain ⟨p0, hp0, hp0le, hiso⟩ := exists_isolating_prime hL1 hSlt (hmemS _ hcw)
  have huniq : ∀ w', CertifiedWord check certLength n L w' →
      wordValue w' % p0 = wordValue (word L) % p0 → w' = word L := fun w' hw' hmod =>
    wordValue_injective (by rw [hw'.1, hlen]) (hiso _ (hmemS w' hw') hmod)
  have hnL : n ≤ L :=
    (Nat.le_pow_clog (by decide) n).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ hD))
  have hSrange : S.card ≤ 2 ^ L := by
    have : S ⊆ Finset.range (2 ^ L) := fun x hx => Finset.mem_range.mpr (hSlt x hx)
    simpa using Finset.card_le_card this
  have hLsq : L ^ 2 ≤ 2 ^ (2 * L) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
  have hp0big : p0 < 2 ^ (3 * (L + 1)) := by
    calc p0 ≤ 4 * S.card * L ^ 2 := hp0le
      _ ≤ 4 * 2 ^ L * 2 ^ (2 * L) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hSrange) hLsq
      _ = 2 ^ (3 * L + 2) := by
          rw [show 3 * L + 2 = L + 2 * L + 2 by ring, pow_add, pow_add]; ring
      _ < 2 ^ (3 * (L + 1)) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hp0small : p0 < 2 ^ ((n + ell) ^ power + 1 + 3 + 2 * ell) := by
    calc p0 ≤ 4 * S.card * L ^ 2 := hp0le
      _ ≤ 4 * 2 ^ ((n + ell) ^ power + 1) * (2 ^ ell) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hScard)
      _ = 2 ^ ((n + ell) ^ power + 1 + 2 + 2 * ell) := by
          rw [← pow_mul, show (n + ell) ^ power + 1 + 2 + 2 * ell =
            ((n + ell) ^ power + 1) + 2 + ell * 2 by ring, pow_add, pow_add]
          ring
      _ < 2 ^ ((n + ell) ^ power + 1 + 3 + 2 * ell) :=
          Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨steps, hsteps, hprints⟩ :=
    hdecode n L p0 (word L) (by omega) hnL hp0.pos hp0big hcw huniq
  refine hthr L (by omega) _ ?_ steps ?_ hprints
  · have hlenA := advice_length_le (n := n) (r := wordValue (word L) % p0) hp0small
      (Nat.mod_lt _ hp0.pos)
    have hpoly := polynomial_le_power n ell power
    calc (decoderAdvice n p0 (wordValue (word L) % p0)).length ^ q
        ≤ (64 * (n + D * Nat.clog 2 n + 1) ^ (power + 1)) ^ q :=
          Nat.pow_le_pow_left (hlenA.trans hpoly) q
      _ ≤ (2 ^ (D * Nat.clog 2 n)) ^ p := hadv n (by omega)
      _ = id L ^ p := rfl
  · exact (Nat.pow_le_pow_left hsteps q).trans (decoderTime_le C e p q L hp hL1)

end Sandwich
