import SchubertSandwich.LinearProgramming.Matrix.Inverse
import SchubertSandwich.LinearProgramming.Matrix.BareissFP

/-! # Integer size bounds for the Gram inverse construction

Gram entries have size at most `d U²`; coordinate borders also contain ones.
Existing determinant bounds then control every fraction-free intermediate.
-/

namespace LinearProgramming

open Matrix

/-- The dimension factor in the Hadamard bound fits the quadratic exponent. -/
private theorem dimension_power_le_two_pow (k : ℕ) : k ^ k ≤ 2 ^ (k * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

/-- A binary coefficient bound gives an explicit polynomial exponent for the bordered-minor
bound. -/
private theorem minorBound_le_two_pow {n U b : ℕ} (hU : U + 1 ≤ 2 ^ b) :
    minorBound n U ≤ 2 ^ ((n + 1) * (n + 1) + (n + 1) * b) := by
  calc minorBound n U = (n + 1) ^ (n + 1) * (U + 1) ^ (n + 1) := by
        rw [minorBound, mul_pow]
    _ ≤ 2 ^ ((n + 1) * (n + 1)) * (2 ^ b) ^ (n + 1) :=
        Nat.mul_le_mul (dimension_power_le_two_pow _) (Nat.pow_le_pow_left hU _)
    _ = 2 ^ ((n + 1) * (n + 1) + (n + 1) * b) := by rw [← pow_mul, ← pow_add]; ring_nf

/-- Adding one to a power of two is bounded by the next power of two. -/
private theorem two_pow_add_one_le (L : ℕ) : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
  rw [pow_succ]
  have := Nat.one_le_two_pow (n := L)
  omega

/-- A uniform bound for all entries of any Gram coordinate border. -/
def inverseEntryBound (d U : ℕ) : ℕ := max 1 (d * U ^ 2)

/-- A common bound for every bordered determinant and pivot used by inversion. -/
def inverseMinorBound (d U : ℕ) : ℕ := minorBound (d + 1) (inverseEntryBound d U)

/-- Gram entries are sums of `d` products of bounded input entries. -/
theorem abs_inverseGram_le {B : ℕ → ℕ → ℤ} {d U : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (U : ℤ)) {i j : ℕ}
    (hi : i < d) (hj : j < d) : |inverseGram B d i j| ≤ (d : ℤ) * (U : ℤ) ^ 2 := by
  unfold inverseGram gram
  calc
    _ ≤ ∑ k : Fin d, |B k i * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d, (U : ℤ) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, pow_two]
      exact mul_le_mul (hB k k.isLt i hi) (hB k k.isLt j hj) (abs_nonneg _) (by positivity)
    _ = _ := by simp

/-- Every entry in the active coordinate border has the common integer size bound. -/
theorem abs_inverseBorder_le {B : ℕ → ℕ → ℤ} {d U : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (U : ℤ)) (i j : ℕ) :
    ∀ a < d + 1, ∀ b < d + 1,
      |inverseBorder B d i j a b| ≤ (inverseEntryBound d U : ℤ) := by
  have hone : (1 : ℤ) ≤ (inverseEntryBound d U : ℤ) := by
    exact_mod_cast (Nat.le_max_left 1 (d * U ^ 2))
  have hgram : (d : ℤ) * (U : ℤ) ^ 2 ≤ (inverseEntryBound d U : ℤ) := by
    exact_mod_cast (Nat.le_max_right 1 (d * U ^ 2))
  intro a _ b _
  unfold inverseBorder
  split_ifs with ha hb hc hb hc
  · exact (abs_inverseGram_le hB ha hb).trans hgram
  · simpa only [abs_one] using hone
  · simpa only [abs_zero] using (le_trans (by norm_num : (0 : ℤ) ≤ 1) hone)
  · simpa only [abs_one] using hone
  · simpa only [abs_zero] using (le_trans (by norm_num : (0 : ℤ) ≤ 1) hone)
  · simpa only [abs_zero] using (le_trans (by norm_num : (0 : ℤ) ≤ 1) hone)

/-- Every signed border numerator fits the common minor bound. -/
theorem abs_inverseCofactor_le {B : ℕ → ℕ → ℤ} {d U : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (U : ℤ)) (i j : ℕ) :
    |inverseCofactor B d i j| ≤ (inverseMinorBound d U : ℤ) := by
  rw [inverseCofactor, abs_neg]
  exact abs_borderedMinor_le_minorBound (by omega) (by omega) (by omega)
    (abs_inverseBorder_le hB i j)

/-- The common inverse denominator fits the same minor bound. -/
theorem abs_inverseDen_le {B : ℕ → ℕ → ℤ} {d U : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (U : ℤ)) :
    |inverseDen B d| ≤ (inverseMinorBound d U : ℤ) := by
  change |leadMinor (inverseGram B d) d| ≤ _
  rw [← inverseBorder_leadMinor B d 0 0 d le_rfl]
  exact abs_leadMinor_le_minorBound (by omega) (abs_inverseBorder_le hB 0 0)

/-- Multiplying the Gram cofactors by the original transpose preserves an explicit size budget. -/
theorem abs_inverseNum_le {B : ℕ → ℕ → ℤ} {d U : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (U : ℤ)) (D : ℤ) (i : ℕ)
    {j : ℕ} (hj : j < d) :
    |inverseNum B d D i j| ≤ |D| * d * (inverseMinorBound d U : ℤ) * U := by
  have hsum : |∑ k : Fin d, inverseCofactor B d i k * B j k| ≤
      (d : ℤ) * ((inverseMinorBound d U : ℤ) * U) := by
    calc
      _ ≤ ∑ k : Fin d, |inverseCofactor B d i k * B j k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, (inverseMinorBound d U : ℤ) * U := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (abs_inverseCofactor_le hB i k) (hB j hj k k.isLt)
          (abs_nonneg _) (by positivity)
      _ = _ := by simp
  rw [inverseNum, abs_mul]
  calc
    _ ≤ |D| * ((d : ℤ) * ((inverseMinorBound d U : ℤ) * U)) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = _ := by ring

/-- Polynomial exponent bounding all inversion minors for input entries at most `2^u`. -/
def inverseMinorExp (d u : ℕ) : ℕ := (d + 2) ^ 2 + (d + 2) * (d + 2 * u + 1)

/-- Gram coordinate-border entries have a bound whose bit length is linear in `d` and `u`. -/
theorem inverseEntryBound_le_two_pow (d u : ℕ) :
    inverseEntryBound d (2 ^ u) ≤ 2 ^ (d + 2 * u) := by
  apply max_le (Nat.one_le_two_pow)
  calc
    d * (2 ^ u) ^ 2 ≤ 2 ^ d * (2 ^ u) ^ 2 :=
      Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- Every inversion minor has a power-of-two bound with the displayed polynomial exponent. -/
theorem inverseMinorBound_le_two_pow (d u : ℕ) :
    inverseMinorBound d (2 ^ u) ≤ 2 ^ inverseMinorExp d u := by
  have hU : inverseEntryBound d (2 ^ u) + 1 ≤ 2 ^ (d + 2 * u + 1) :=
    (Nat.add_le_add_right (inverseEntryBound_le_two_pow d u) 1).trans
      (two_pow_add_one_le (d + 2 * u))
  simpa only [inverseMinorBound, inverseMinorExp, pow_two, Nat.add_assoc,
    Nat.reduceAdd] using (minorBound_le_two_pow (n := d + 1) hU)

/-- The squared elimination budget fits a word width polynomial in the dimension and entry bits. -/
theorem inverseMinorBound_sq_lt_two_pow (d u : ℕ) :
    (inverseMinorBound d (2 ^ u) : ℤ) ^ 2 < (2 : ℤ) ^ (2 * inverseMinorExp d u + 1) := by
  have hbound : (inverseMinorBound d (2 ^ u)) ^ 2 ≤
      (2 ^ inverseMinorExp d u) ^ 2 :=
    Nat.pow_le_pow_left (inverseMinorBound_le_two_pow d u) 2
  have hstrict : (2 ^ inverseMinorExp d u) ^ 2 < 2 ^ (2 * inverseMinorExp d u + 1) := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact_mod_cast hbound.trans_lt hstrict

/-- The integer inverse output has a polynomial bit budget including its input denominator. -/
theorem abs_inverseNum_le_two_pow {B : ℕ → ℕ → ℤ} {d u v : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (i : ℕ) {j : ℕ} (hj : j < d) :
    |inverseNum B d D i j| ≤ (2 : ℤ) ^ (v + d + inverseMinorExp d u + u) := by
  have hB' : ∀ a < d, ∀ b < d, |B a b| ≤ ((2 ^ u : ℕ) : ℤ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hB
  have hminor : (inverseMinorBound d (2 ^ u) : ℤ) ≤
      (2 : ℤ) ^ inverseMinorExp d u := by
    exact_mod_cast inverseMinorBound_le_two_pow d u
  have hdim : (d : ℤ) ≤ (2 : ℤ) ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
  calc
    _ ≤ |D| * d * (inverseMinorBound d (2 ^ u) : ℤ) * (2 ^ u : ℕ) :=
      abs_inverseNum_le hB' D i hj
    _ ≤ (2 : ℤ) ^ v * 2 ^ d * 2 ^ inverseMinorExp d u * 2 ^ u := by
      apply mul_le_mul (by
        apply mul_le_mul (by
          exact mul_le_mul hD hdim (by positivity) (by positivity))
          hminor (by positivity) (by positivity)) (by simp) (by positivity) (by positivity)
    _ = _ := by simp only [← pow_add]

/-- The absolute inverse row sums have the same polynomial bit budget with one dimension factor. -/
theorem inverseRowSum_le_two_pow {B : ℕ → ℕ → ℤ} {d u v : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (i : ℕ) :
    inverseRowSum B d D i ≤ (2 : ℤ) ^ (v + 2 * d + inverseMinorExp d u + u) := by
  have hsum : inverseRowSum B d D i ≤
      (d : ℤ) * 2 ^ (v + d + inverseMinorExp d u + u) := by
    unfold inverseRowSum
    calc
      _ ≤ ∑ _j : Fin d, (2 : ℤ) ^ (v + d + inverseMinorExp d u + u) :=
        Finset.sum_le_sum fun j _ => abs_inverseNum_le_two_pow hB D hD i j.isLt
      _ = _ := by simp
  have hdim : (d : ℤ) ≤ (2 : ℤ) ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
  calc
    _ ≤ (d : ℤ) * 2 ^ (v + d + inverseMinorExp d u + u) := hsum
    _ ≤ 2 ^ d * 2 ^ (v + d + inverseMinorExp d u + u) :=
      mul_le_mul_of_nonneg_right hdim (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- Integer inverse action numerators retain a polynomial bit budget for bounded vectors. -/
theorem inverseMulVecNum_le_two_pow {B : ℕ → ℕ → ℤ} {d u v x : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (X : ℕ → ℤ) (hX : ∀ j < d, |X j| ≤ (2 : ℤ) ^ x)
    (i : ℕ) :
    |inverseMulVecNum B d D X i| ≤
      (2 : ℤ) ^ (v + 2 * d + inverseMinorExp d u + u + x) := by
  have hsum : |inverseMulVecNum B d D X i| ≤ inverseRowSum B d D i * 2 ^ x := by
    unfold inverseMulVecNum inverseRowSum
    calc
      _ ≤ ∑ j : Fin d, |inverseNum B d D i j * X j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, |inverseNum B d D i j| * 2 ^ x :=
        Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hX j j.isLt) (abs_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  calc
    _ ≤ inverseRowSum B d D i * 2 ^ x := hsum
    _ ≤ 2 ^ (v + 2 * d + inverseMinorExp d u + u) * 2 ^ x :=
      mul_le_mul_of_nonneg_right (inverseRowSum_le_two_pow hB D hD i) (by positivity)
    _ = _ := by rw [← pow_add]

end LinearProgramming
