import Mathlib.NumberTheory.Chebyshev

/-!
# Prime isolation of a word among a set of words

Source: Buhrman, Fortnow, Laplante, *Resource-bounded Kolmogorov complexity revisited*,
SIAM J. Comput. 31 (2001), Lemma 3.1.

Regard each length-`L` word as an integer in `[0, 2^L)` and fix `a ∈ S`. Then there is a prime
`p ≤ 4|S|L²` such that `a` is the unique element of `S` with residue `a mod p`.

The proof counts primes. A nonzero integer below `2^L` has fewer than `L` distinct prime
factors, so at most `(|S| - 1)(L - 1)` primes divide some difference `x - a` with
`x ∈ S \ {a}`. On the other hand, `2^N ≤ (N + 1) · lcm(1, …, N) ≤ (N + 1) · N^{π(N)}`, which
forces more primes up to `N = 4|S|L²` than there are such bad primes.
-/

namespace StrongHardness

open Finset

/-- A positive integer below `2 ^ L` has fewer than `L` distinct prime factors. -/
private lemma card_primeFactors_lt {d L : ℕ} (hd : d ≠ 0) (hdL : d < 2 ^ L) :
    d.primeFactors.card < L := by
  have h1 : 2 ^ d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p :=
    pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ d.primeFactors, p ≤ d :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.prod_primeFactors_dvd d)
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt (h1.trans h2) hdL)

/-- Chebyshev-type lower bound: `2 ^ N ≤ (N + 1) · N ^ #(primes ≤ N)`. -/
private lemma two_pow_le_primesLE (N : ℕ) (hN : N ≠ 0) :
    2 ^ N ≤ (N + 1) * N ^ (Nat.primesLE N).card := by
  refine (Chebyshev.two_pow_le_mul_lcmUpto N).trans (Nat.mul_le_mul_left _ ?_)
  rw [Nat.lcmUpto_eq_prod_pow_log]
  exact prod_le_pow_card _ _ _ fun p _ => Nat.pow_log_le_self p hN

/-- The elementary estimate `4 · 2^L · L² + 1 ≤ 16^L` for `L ≥ 1`. -/
private lemma four_mul_le_sixteen_pow {L : ℕ} (hL : 1 ≤ L) : 4 * 2 ^ L * L ^ 2 + 1 ≤ 16 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    rw [pow_succ 2, pow_succ 16]
    have h1 : 2 ^ L * L ≤ 2 ^ L * L ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    have h2 : 2 ^ L ≤ 2 ^ L * L := Nat.le_mul_of_pos_right _ hL
    generalize 2 ^ L = t at *
    generalize 16 ^ L = u at *
    ring_nf at *
    omega

/-- The numerical heart of the argument: with `N = 4(m+1)L²`, `m ≥ 1` and `m + 1 ≤ 2^L`, one
has `(N + 1) · N^{m(L-1)} < 2^N`. -/
private lemma key_ineq {m l : ℕ} (hm : 1 ≤ m) (hml : m + 1 ≤ 2 ^ (l + 1)) :
    (4 * (m + 1) * (l + 1) ^ 2 + 1) * (4 * (m + 1) * (l + 1) ^ 2) ^ (m * l) <
      2 ^ (4 * (m + 1) * (l + 1) ^ 2) := by
  set N := 4 * (m + 1) * (l + 1) ^ 2 with hN
  have hN16 : N + 1 ≤ 16 ^ (l + 1) := by
    have := four_mul_le_sixteen_pow (L := l + 1) (by omega)
    have : N ≤ 4 * 2 ^ (l + 1) * (l + 1) ^ 2 := by
      rw [hN]; gcongr
    omega
  calc (N + 1) * N ^ (m * l) ≤ 16 ^ (l + 1) * (16 ^ (l + 1)) ^ (m * l) := by
        gcongr; omega
    _ = 2 ^ (4 * ((l + 1) * (m * l + 1))) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1; ring
    _ < 2 ^ N := by
        apply Nat.pow_lt_pow_right (by norm_num)
        rw [hN]
        have : m * l + 1 < (m + 1) * (l + 1) := by nlinarith
        nlinarith

/-- **Prime isolation** (Buhrman–Fortnow–Laplante, Lemma 3.1). If every element of `S` is
below `2 ^ L` (a length-`L` word read as an integer) and `a ∈ S`, then some prime
`p ≤ 4 |S| L²` separates `a` from the rest of `S`: `a` is the only element of `S` that is
congruent to `a` modulo `p`. -/
theorem exists_isolating_prime {L : ℕ} (hL : 1 ≤ L) {S : Finset ℕ} (hS : ∀ x ∈ S, x < 2 ^ L)
    {a : ℕ} (ha : a ∈ S) :
    ∃ p, p.Prime ∧ p ≤ 4 * S.card * L ^ 2 ∧ ∀ x ∈ S, x % p = a % p → x = a := by
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  -- The trivial case `S = {a}`.
  by_cases h1 : S.card = 1
  · obtain ⟨b, hb⟩ := card_eq_one.mp h1
    refine ⟨2, Nat.prime_two, ?_, fun x hx _ => ?_⟩
    · rw [h1]; nlinarith
    · rw [hb, mem_singleton] at hx ha; rw [hx, ha]
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by have := card_pos.mpr ⟨a, ha⟩; omega⟩
  have hm1 : 1 ≤ m := by omega
  have hcard : m + 1 ≤ 2 ^ (l + 1) := by
    rw [← hm, ← card_range (2 ^ (l + 1))]
    exact card_le_card fun x hx => mem_range.mpr (hS x hx)
  -- The bad primes: those dividing some nonzero difference `x - a`, `x ∈ S \ {a}`.
  set Bad := (S.erase a).biUnion fun x => ((a : ℤ) - x).natAbs.primeFactors
  have hBad : Bad.card ≤ m * l := by
    have := card_biUnion_le_card_mul (S.erase a)
      (fun x => ((a : ℤ) - x).natAbs.primeFactors) l ?_
    · rwa [card_erase_of_mem ha, hm, Nat.add_sub_cancel] at this
    intro x hx
    have hxS := mem_of_mem_erase hx
    have hxa := ne_of_mem_erase hx
    have := hS x hxS
    have := hS a ha
    have := card_primeFactors_lt (d := ((a : ℤ) - x).natAbs) (L := l + 1) (by omega) (by omega)
    omega
  set N := 4 * S.card * (l + 1) ^ 2 with hN
  -- Some prime up to `N` is not bad.
  obtain ⟨p, hpN, hpBad⟩ : ∃ p ∈ Nat.primesLE N, p ∉ Bad := by
    by_contra! hcon
    have hle : (Nat.primesLE N).card ≤ m * l := (card_le_card hcon).trans hBad
    have h2 := two_pow_le_primesLE N (by rw [hN, hm]; positivity)
    have h3 : (N + 1) * N ^ (Nat.primesLE N).card ≤ (N + 1) * N ^ (m * l) := by
      gcongr
      rw [hN, hm]; nlinarith
    have h4 := key_ineq hm1 hcard
    rw [hN, hm] at h2 h3
    omega
  refine ⟨p, Nat.prime_of_mem_primesLE hpN, Nat.le_of_mem_primesLE hpN, fun x hx hxp => ?_⟩
  by_contra hxa
  apply hpBad
  refine mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxa, hx⟩, ?_⟩
  have hdvd : (p : ℤ) ∣ (a : ℤ) - x := (Nat.modEq_iff_dvd).mp hxp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hpN, Int.natCast_dvd.mp hdvd,
    by omega⟩

end StrongHardness
