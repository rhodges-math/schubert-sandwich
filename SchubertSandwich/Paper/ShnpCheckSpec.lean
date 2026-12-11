import SchubertSandwich.Paper.ShnpCertificateCheck
import SchubertSandwich.Paper.ConditionalTargetDyadicEncoding
import SchubertSandwich.StrongHardness.CertifiedWords

/-! # What the strong-hardness certificate check accepts

On a well-formed input `certificateTuple n L w (pair z bits)` with `z` a balanced triple of rank
`n ≥ 2` and `w` the word of a table `a`, the integer check `Sandwich.ShnpAccepts` accepts exactly
when the grid point read from `bits` passes the certificate test `Sandwich.ShnpPasses` for the
target `t(a)` of (6.23) and the tolerance `τ = 2⁻ᵀ`, `T = b(n) · 4d(L + 2)`
(`Sandwich.shnpAccepts_certificateTuple_iff`). The value comparisons clear denominators, and the
least-singular-value test is decided by the signs of the leading principal minors of the
integer Gram matrix, read from fraction-free elimination at a width that holds all of them.
-/

noncomputable section

namespace Sandwich

open Complexity ConditionalCounting Encodings LinearProgramming RelativizedClasses

/-- The cleared value comparison is the real comparison with tolerance `2^-(T + 1)`. -/
theorem shnp_value_iff {V N D : ℤ} (hD : 0 < D) (E T : ℕ) :
    |(V : ℝ) / D - (N : ℝ) * ((2 : ℝ) ^ E)⁻¹| ≤ ((2 : ℝ) ^ (T + 1))⁻¹ ↔
      -(D * 2 ^ E) ≤ (V * 2 ^ E - N * D) * 2 ^ (T + 1) ∧
        (V * 2 ^ E - N * D) * 2 ^ (T + 1) ≤ D * 2 ^ E := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hP : (0 : ℝ) < D * 2 ^ E * 2 ^ (T + 1) := by positivity
  have hkey : (V : ℝ) / D - (N : ℝ) * ((2 : ℝ) ^ E)⁻¹ =
      (((V * 2 ^ E - N * D) * 2 ^ (T + 1) : ℤ) : ℝ) / (D * 2 ^ E * 2 ^ (T + 1)) := by
    push_cast
    field_simp
  have hc : ((2 : ℝ) ^ (T + 1))⁻¹ = (((D * 2 ^ E : ℤ)) : ℝ) / (D * 2 ^ E * 2 ^ (T + 1)) := by
    push_cast
    field_simp
  rw [hkey, hc, abs_div, abs_of_pos hP, div_le_div_iff_of_pos_right hP, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- An entry bound for the integer Gram matrix of numerators bounded by `2^W`. -/
theorem shnpGram_entry_le {d T W a : ℕ} {A : ℕ → ℕ → ℤ} (hA : ∀ r c, |A r c| ≤ 2 ^ W)
    (j l : ℕ) :
    |shnpGram (T + 1) (2 ^ (a + 2)) A d j l| ≤ 2 ^ (2 * T + 2 * W + 2 * a + d + 7) := by
  have h2 : (1 : ℤ) ≤ 2 := by norm_num
  have hsum : |∑ r ∈ Finset.range d, A r j * A r l| ≤ d * (2 ^ W * 2 ^ W) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ r ∈ Finset.range d, ((2 : ℤ) ^ W * 2 ^ W) := by
        apply Finset.sum_le_sum
        intro r _
        rw [abs_mul]
        exact mul_le_mul (hA _ _) (hA _ _) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  have hd : (d : ℤ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hfour : (4 : ℤ) ^ (T + 1) = 2 ^ (2 * T + 2) := by
    rw [show 2 * T + 2 = 2 * (T + 1) by ring, pow_mul]
    norm_num
  have hite : |(if j = l then ((2 : ℤ) ^ (a + 2)) ^ 2 else 0 : ℤ)| ≤ 2 ^ (2 * a + 4) := by
    by_cases h : j = l
    · simp only [h, ↓reduceIte]
      rw [abs_of_nonneg (by positivity), ← pow_mul]
      exact pow_le_pow_right₀ h2 (by omega)
    · simp only [h, ↓reduceIte, abs_zero]
      positivity
  have hmain : |(4 : ℤ) ^ (T + 1) * ∑ r ∈ Finset.range d, A r j * A r l| ≤
      2 ^ (2 * T + 2 * W + 2 * a + d + 6) := by
    rw [abs_mul, abs_of_nonneg (by positivity), hfour]
    calc
      (2 : ℤ) ^ (2 * T + 2) * |∑ r ∈ Finset.range d, A r j * A r l| ≤
          2 ^ (2 * T + 2) * (2 ^ d * (2 ^ W * 2 ^ W)) := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_right hd (by positivity))
      _ = 2 ^ (2 * T + 2 + d + W + W) := by simp only [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ h2 (by omega)
  unfold shnpGram
  calc
    _ ≤ 2 ^ (2 * T + 2 * W + 2 * a + d + 6) + 2 ^ (2 * a + 4) :=
      (abs_sub _ _).trans (add_le_add hmain hite)
    _ ≤ 2 ^ (2 * T + 2 * W + 2 * a + d + 6) + 2 ^ (2 * T + 2 * W + 2 * a + d + 6) :=
      add_le_add_right (pow_le_pow_right₀ h2 (by omega)) _
    _ = 2 ^ (2 * T + 2 * W + 2 * a + d + 7) := by rw [← two_mul, ← pow_succ']

/-- The square of the bordered-minor bound for entries at most `2^B` in dimension `d`. -/
theorem minorBound_two_pow_sq_lt (d B : ℕ) :
    (minorBound d (2 ^ B) : ℤ) ^ 2 < 2 ^ (2 * ((d + B + 1) * (d + 1)) + 1) := by
  have hmb : minorBound d (2 ^ B) ≤ 2 ^ ((d + B + 1) * (d + 1)) := by
    unfold minorBound
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    rw [pow_add, pow_add, pow_one]
    have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have h3 : 2 ^ B + 1 ≤ 2 ^ B * 2 := by have := Nat.one_le_two_pow (n := B); omega
    calc
      (d + 1) * (2 ^ B + 1) ≤ 2 ^ d * (2 ^ B * 2) := Nat.mul_le_mul h1 h3
      _ = _ := by ring
  have hmb' : (minorBound d (2 ^ B) : ℤ) ≤ ((2 ^ ((d + B + 1) * (d + 1)) : ℕ) : ℤ) := by
    exact_mod_cast hmb
  calc
    (minorBound d (2 ^ B) : ℤ) ^ 2 ≤ ((2 ^ ((d + B + 1) * (d + 1)) : ℕ) : ℤ) ^ 2 := by
      gcongr
    _ = 2 ^ (2 * ((d + B + 1) * (d + 1))) := by push_cast; rw [← pow_mul, mul_comm]
    _ < _ := pow_lt_pow_right₀ (by norm_num) (by omega)

/-- The entries of the integer Gram matrix and its bordered minors fit the Gram width. -/
theorem shnpGramMatrix_bounds (b : Polynomial ℕ) (x : List Bool) :
    (∀ j < shnpDim x, ∀ l < shnpDim x,
        |shnpGramMatrix b x j l| ≤ ((2 ^ shnpGramEntryExp b x : ℕ) : ℤ)) ∧
      (minorBound (shnpDim x) (2 ^ shnpGramEntryExp b x) : ℤ) ^ 2 <
        2 ^ (shnpGramWidth b x - 1) := by
  have hA (r c : ℕ) : |shnpNum b x (c + 1) r| ≤ 2 ^ shnpNumWidth b x := by
    have h := shnpNum_fits b x (c + 1) r
    unfold Fits at h
    exact h.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  constructor
  · intro j _ l _
    have h := shnpGram_entry_le (d := shnpDim x) (T := shnpRadiusExp b x)
      (a := shnpPrecision b x) (A := fun r c => shnpNum b x (c + 1) r) (fun r c => hA r c) j l
    push_cast
    exact h.trans (pow_le_pow_right₀ (by norm_num) (by unfold shnpGramEntryExp; omega))
  · have hW : shnpGramWidth b x - 1 =
        2 * ((shnpDim x + shnpGramEntryExp b x + 1) * (shnpDim x + 1)) + 1 := by
      unfold shnpGramWidth
      omega
    rw [hW]
    exact minorBound_two_pow_sq_lt _ _

/-- The elimination test accepts exactly when every leading minor of the integer Gram matrix
is positive. -/
theorem bareissPositive_shnpGramMatrix_iff (b : Polynomial ℕ) (x : List Bool) :
    BareissPositive (shnpGramWidth b x) (shnpDim x) (shnpGramMatrix b x) ↔
      ∀ k < shnpDim x, 0 < leadMinor (shnpGramMatrix b x) (k + 1) := by
  obtain ⟨hH, hW⟩ := shnpGramMatrix_bounds b x
  exact bareissPositive_iff (U := 2 ^ shnpGramEntryExp b x) hH hW

end Sandwich
