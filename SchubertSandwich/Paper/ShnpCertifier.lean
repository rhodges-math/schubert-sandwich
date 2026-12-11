import SchubertSandwich.Paper.ShnpCertifierCore
import SchubertSandwich.Paper.ShnpCertificateCheck

/-! # Polynomial-time certificates for the exceptional neighborhoods

This module proves the certificate statement (eq:shnp-cover) of Appendix A: for every polynomial
`b` there are a polynomial-time check and a polynomial certificate length such that, for every
rank `n ≥ 2` and every table `a` of length `L = 2^ℓ`, with `τ = encodedTargetRadius (b n) d L`,

* if the target `t(a)` lies within `τ / 4` of the exceptional values at threshold `τ / 4` of some
  balanced triple of rank `n`, then the word `a` is certified;
* if the word `a` is certified, then `t(a)` lies within `τ` of the exceptional values at
  threshold `τ` of some balanced triple of rank `n`.

A certificate is `pair z bits`: the triple code `z` and the grid numerators of a cube point, as
`d` fixed fields of width `q + 1`, `q = T + 5d + 24`, `τ = 2⁻ᵀ`. The check is
`Sandwich.ShnpAccepts`; its polynomial-time bound is `Sandwich.shnpAccepts_fpPred`, and its
meaning is `Sandwich.shnpAccepts_iff`. The analytic estimates are in
`SchubertSandwich.Paper.ShnpCertificateSound` and `SchubertSandwich.Paper.ShnpCertificateComplete`,
whose module docstrings record the departures from the paper's constants.
-/

noncomputable section

namespace Sandwich

open Complexity ConditionalCounting Encodings LinearProgramming RelativizedClasses
  Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- The certificate length bound `2(3m(4m + 2) + 8) + 2 + 2m²(8 b(m) m² (m + 2) + 10m² + 25)`. -/
def shnpCertLength (b : Polynomial ℕ) : Polynomial ℕ :=
  2 * (3 * Polynomial.X * (4 * Polynomial.X + 2) + 8) + 2 +
    2 * Polynomial.X ^ 2 * (b * (8 * Polynomial.X ^ 2 * (Polynomial.X + 2)) +
      10 * Polynomial.X ^ 2 + 25)

/-- The certificate of a triple code of length `Z` and its grid fields fits the bound. -/
theorem shnpCertLength_bound (b : Polynomial ℕ) {n L Z : ℕ} (hZ : Z ≤ 3 * n * (4 * n + 2) + 8) :
    2 * Z + 2 + coordinateDimension n * (shnpGridExponent (coordinateDimension n)
      (b.eval n * targetRadiusExponent (coordinateDimension n) L) + 1) ≤
        (shnpCertLength b).eval (n + L) := by
  have hn : n ≤ n + L := Nat.le_add_right n L
  have hL : L ≤ n + L := Nat.le_add_left L n
  have hb : b.eval n ≤ b.eval (n + L) := polynomial_eval_mono_nat b hn
  have heq : coordinateDimension n * (shnpGridExponent (coordinateDimension n)
      (b.eval n * targetRadiusExponent (coordinateDimension n) L) + 1) =
        2 * n ^ 2 * (b.eval n * (8 * n ^ 2 * (L + 2)) + 10 * n ^ 2 + 25) := by
    unfold coordinateDimension shnpGridExponent targetRadiusExponent
    ring
  have hmono : 2 * (3 * n * (4 * n + 2) + 8) + 2 +
      2 * n ^ 2 * (b.eval n * (8 * n ^ 2 * (L + 2)) + 10 * n ^ 2 + 25) ≤
        2 * (3 * (n + L) * (4 * (n + L) + 2) + 8) + 2 + 2 * (n + L) ^ 2 *
          (b.eval (n + L) * (8 * (n + L) ^ 2 * ((n + L) + 2)) + 10 * (n + L) ^ 2 + 25) := by
    gcongr
  simp only [shnpCertLength, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  rw [heq]
  omega

/-- The exceptional values of a triple code are its polar exceptional values. -/
theorem conditionalExceptionalValues_eq_polar (z : List Bool) (hz : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (τ : ℝ) :
    conditionalExceptionalValues z hz hb τ = polarExceptionalValues (inputPermutation 0 z hz)
      (inputPermutation 1 z hz) (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb) τ :=
  conditionalExceptionalValues_spec z hz hb τ

/-- Completeness, transported from a triple of permutations to its code. -/
theorem shnp_complete_transport (b : Polynomial ℕ) {check : List Bool → Bool}
    (hcheck : ∀ x, ShnpAccepts b x ↔ check x = true) {n : ℕ} (z : List Bool)
    (hZ : inputDimension z = n) (hz : ValidPermutationTriple z)
    (triple : Fin 3 → Equiv.Perm (Fin n))
    (hperm : ∀ i, HEq (inputPermutation i z hz) (triple i))
    (bal : length (triple 2) = length (triple 0) + length (triple 1)) (h2 : 2 ≤ n)
    (hzlen : z.length ≤ 3 * n * (4 * n + 2) + 8) (L : ℕ) (a : Fin L → Bool)
    (h : NearPolarExceptional (triple 0) (triple 1) (triple 2) bal
      (encodedTargetRadius (b.eval n) d[n] L / 4) (targetFromBits (b.eval n) a)) :
    StrongHardness.CertifiedWord check (shnpCertLength b) n L (List.ofFn a) := by
  subst hZ
  have equal : (fun i => inputPermutation i z hz) = triple :=
    funext fun i => eq_of_heq (hperm i)
  subst equal
  have hb : inputIsBalanced z := (inputIsBalanced_iff z hz).mpr bal
  rw [encodedTargetRadius_eq_shnpTol] at h
  have h' : ∃ y ∈ conditionalExceptionalValues z hz hb (((2 : ℝ) ^ shnpTol b z L)⁻¹ / 4),
      ‖y - targetFromBits (b.eval (inputDimension z)) a‖ ≤ ((2 : ℝ) ^ shnpTol b z L)⁻¹ / 4 := by
    rw [conditionalExceptionalValues_eq_polar]
    exact h
  obtain ⟨bits, hlen, hacc⟩ := shnp_complete_code b z hz hb h2 L a h'
  refine ⟨List.length_ofFn, pair z bits, ?_, (hcheck _).mp hacc⟩
  rw [pair_length, hlen]
  exact shnpCertLength_bound b hzlen

/-- Soundness, transported from a triple code to its permutations. -/
theorem shnp_sound_transport (b : Polynomial ℕ) {n : ℕ} (z : List Bool)
    (hZ : inputDimension z = n) (hz : ValidPermutationTriple z) (hb : inputIsBalanced z)
    (L : ℕ) (a : Fin L → Bool)
    (h : ∃ y ∈ conditionalExceptionalValues z hz hb ((2 : ℝ) ^ shnpTol b z L)⁻¹,
      ‖y - targetFromBits (b.eval (inputDimension z)) a‖ ≤ ((2 : ℝ) ^ shnpTol b z L)⁻¹) :
    ∃ (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v),
      NearPolarExceptional u v w bal (encodedTargetRadius (b.eval n) d[n] L)
        (targetFromBits (b.eval n) a) := by
  subst hZ
  refine ⟨inputPermutation 0 z hz, inputPermutation 1 z hz, inputPermutation 2 z hz,
    (inputIsBalanced_iff z hz).mp hb, ?_⟩
  rw [encodedTargetRadius_eq_shnpTol]
  unfold NearPolarExceptional
  rw [← conditionalExceptionalValues_eq_polar]
  exact h

/-- **The certificate statement (eq:shnp-cover).** For every polynomial `b` there are a
polynomial-time check and a polynomial certificate length such that, for every rank `n ≥ 2` and
table `a` of length `2^ℓ`, with `τ = encodedTargetRadius (b n) d L`: a target within `τ / 4` of
the exceptional values at threshold `τ / 4` of a balanced triple is certified, and a certified
target is within `τ` of the exceptional values at threshold `τ` of a balanced triple. -/
theorem exists_shnpCertifier (b : Polynomial ℕ) :
    ∃ (check : List Bool → Bool) (certLength : Polynomial ℕ),
      (fun x => [check x]) ∈ Complexity.FP ∧
      ∀ n ell : ℕ, 2 ≤ n → ∀ a : Fin (2 ^ ell) → Bool,
        ((∃ (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v),
            NearPolarExceptional u v w bal
              (encodedTargetRadius (b.eval n) d[n] (2 ^ ell) / 4) (targetFromBits (b.eval n) a)) →
          StrongHardness.CertifiedWord check certLength n (2 ^ ell) (List.ofFn a)) ∧
        (StrongHardness.CertifiedWord check certLength n (2 ^ ell) (List.ofFn a) →
          ∃ (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v),
            NearPolarExceptional u v w bal
              (encodedTargetRadius (b.eval n) d[n] (2 ^ ell)) (targetFromBits (b.eval n) a)) := by
  obtain ⟨check, hFP, hcheck⟩ := shnpAccepts_fpPred b
  refine ⟨check, shnpCertLength b, hFP, fun n ell hn a => ⟨?_, ?_⟩⟩
  · rintro ⟨u, v, w, bal, h⟩
    let triple : Fin 3 → Equiv.Perm (Fin n) := ![u, v, w]
    let z := encodeTriple (List.ofFn fun i => (triple 0 i).val)
      (List.ofFn fun i => (triple 1 i).val) (List.ofFn fun i => (triple 2 i).val)
    have hz : ValidPermutationTriple z := validPermutationTriple_encodeTriple_ofFn triple
    have hdim : inputDimension z = n := by
      unfold z inputDimension
      rw [tripleListLength_encodeTriple _ _ _ (by decide : 0 < 3)]
      simp only [listOf_zero, List.length_ofFn]
    exact shnp_complete_transport b hcheck z hdim hz triple
      (fun i => inputPermutation_inputCode_ofFn_heq triple i hz) bal hn
      (length_encodeTriple_ofFn_le triple) (2 ^ ell) a h
  · rintro ⟨-, c, -, hc⟩
    obtain ⟨hr, hl, hw, -, -⟩ := certificateTuple_fields n (2 ^ ell) (List.ofFn a) c
    obtain ⟨hz, hb, hdim, hex⟩ := shnp_sound_code b hl hw ((hcheck _).mpr hc)
    exact shnp_sound_transport b _ (hdim.trans hr) hz hb (2 ^ ell) a hex

end Sandwich
