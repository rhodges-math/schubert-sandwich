import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Size

/-! # Factors layer: power bounds

`x ≤ N ^ i` is closed under sums (exponent `max + 1` when `2 ≤ N`), products, fixed powers, maxima
and `2 ^ size`; the tactic `pb_tac` applies these rules to a word expression and leaves the exponent
arithmetic to `omega`. -/

namespace RelativizedClasses

/-- Enlarging the exponent preserves a power bound with base at least two. -/
theorem pb_mono {N a i e : ℕ} (hN : 1 ≤ N) (h : a ≤ N ^ i) (hie : i ≤ e) : a ≤ N ^ e :=
  h.trans (Nat.pow_le_pow_right hN hie)

/-- A sum with two power bounds fits one extra power above the larger exponent. -/
theorem pb_add {N a b i j : ℕ} (hN : 2 ≤ N) (ha : a ≤ N ^ i) (hb : b ≤ N ^ j) :
    a + b ≤ N ^ (max i j + 1) := by
  have h1 := pb_mono (by omega) ha (le_max_left i j)
  have h2 := pb_mono (by omega) hb (le_max_right i j)
  calc a + b ≤ N ^ max i j * 2 := by omega
    _ ≤ N ^ max i j * N := Nat.mul_le_mul_left _ hN
    _ = N ^ (max i j + 1) := (pow_succ _ _).symm

/-- Multiplication adds the exponents of the power bounds. -/
theorem pb_mul {N a b i j : ℕ} (ha : a ≤ N ^ i) (hb : b ≤ N ^ j) : a * b ≤ N ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

/-- Taking a power multiplies the exponents of the power bounds. -/
theorem pb_pow {N a i : ℕ} (ha : a ≤ N ^ i) (n : ℕ) : a ^ n ≤ N ^ (i * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha n

/-- The maximum of two bounded values fits the larger power bound. -/
theorem pb_max {N a b i j : ℕ} (hN : 1 ≤ N) (ha : a ≤ N ^ i) (hb : b ≤ N ^ j) :
    max a b ≤ N ^ max i j :=
  max_le (pb_mono hN ha (le_max_left i j)) (pb_mono hN hb (le_max_right i j))

/-- A bound by a power of two gives the same exponent over any base at least two. -/
theorem pb_lit {N : ℕ} (hN : 2 ≤ N) (e : ℕ) {c : ℕ} (h : c ≤ 2 ^ e) : c ≤ N ^ e :=
  h.trans (Nat.pow_le_pow_left hN e)

/-- Two to the bit length is at most twice the input plus one. -/
theorem two_pow_size_le (a : ℕ) : 2 ^ a.size ≤ 2 * a + 1 := by
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h
    simp
  · by_contra hc
    have hs : 0 < a.size := Nat.size_pos.mpr h
    have he : 2 ^ a.size = 2 * 2 ^ (a.size - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hlt : a < 2 ^ (a.size - 1) := by omega
    have := Nat.size_le.mpr hlt
    omega

/-- The power of two at a bounded integer's bit length has a bound in the same base. -/
theorem pb_size {N a i : ℕ} (hN : 2 ≤ N) (ha : a ≤ N ^ i) : 2 ^ a.size ≤ N ^ (max (1 + i) 0 + 1) :=
  (two_pow_size_le a).trans (pb_add hN (pb_mul (pb_lit hN 1 (c := 2) (by norm_num)) ha) (pb_lit hN 0
    (c := 1) (by norm_num)))

/-- Apply the power-bound rules; the leaves are hypotheses `x ≤ N ^ a` and small literals. -/
syntax (name := tacticPowerBound) "pb_tac" : tactic
macro_rules
  | `(tactic| pb_tac) => `(tactic| repeat' (first
      | with_reducible assumption
      | with_reducible apply (config := { newGoals := .nonDependentOnly }) pb_add
      | with_reducible apply (config := { newGoals := .nonDependentOnly }) pb_mul
      | with_reducible apply (config := { newGoals := .nonDependentOnly }) pb_max
      | with_reducible apply (config := { newGoals := .nonDependentOnly }) pb_size
      | with_reducible apply (config := { newGoals := .nonDependentOnly }) pb_pow
      | (with_reducible refine pb_lit (by assumption) 0 ?_; norm_num; done)
      | (with_reducible refine pb_lit (by assumption) 1 ?_; norm_num; done)
      | (with_reducible refine pb_lit (by assumption) 2 ?_; norm_num; done)
      | (with_reducible refine pb_lit (by assumption) 3 ?_; norm_num; done)
      | (with_reducible refine pb_lit (by assumption) 4 ?_; norm_num; done)
      | (with_reducible refine pb_lit (by assumption) 5 ?_; norm_num; done)
      | (with_reducible refine pb_lit (by assumption) 6 ?_; norm_num; done)
      | (with_reducible refine pb_lit (by assumption) 7 ?_; norm_num; done)
      | (with_reducible refine pb_lit (by assumption) 8 ?_; norm_num; done)
      | omega))

/-- Bound an expression by `N ^ e`: run `pb_tac`, then check the exponent with `omega`. -/
syntax (name := tacticClosePowerBound) "pb_close" : tactic
macro_rules
  | `(tactic| pb_close) => `(tactic|
      (apply (config := { newGoals := .nonDependentOnly }) pb_mono
       · omega
       · pb_tac
       · omega))

example {N a b : ℕ} (hN : 2 ≤ N) (ha : a ≤ N ^ 1) (hb : b ≤ N ^ 2) :
    3 * a + b * (a + 1) + max a 4 + 2 ^ (b + 2).size + a ^ 2 + 64 * a ^ 2 ≤ N ^ 20 := by
  pb_close

end RelativizedClasses
