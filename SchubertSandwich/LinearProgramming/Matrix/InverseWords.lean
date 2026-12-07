import SchubertSandwich.LinearProgramming.Matrix.InverseWidth

/-!
# Uniform inverse output words with total rejected branches

Singular matrices and out-of-range column queries receive a zero numerator. The pivot guard
implements this branch in polynomial time, so every bit string has a certified fitting output.
-/

namespace LinearProgramming

open Complexity

/-- A total inverse numerator, returning zero on a singular or unused-column query. -/
def safeInverseNum (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) (i j : ℕ) : ℤ :=
  if (Matrix.of fun a b : Fin d => B a b).det ≠ 0 ∧ j < d then inverseNum B d D i j else 0

/-- A positive total denominator, returning one when the matrix is rejected as singular. -/
def safeInverseDen (B : ℕ → ℕ → ℤ) (d : ℕ) : ℤ :=
  if (Matrix.of fun a b : Fin d => B a b).det ≠ 0 then inverseDen B d else 1

/-- A regular in-range query preserves the canonical inverse numerator. -/
theorem safeInverseNum_of_regular (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) (i j : ℕ)
    (hB : (Matrix.of fun a b : Fin d => B a b).det ≠ 0) (hj : j < d) :
    safeInverseNum B d D i j = inverseNum B d D i j := ite_eq_left ⟨hB, hj⟩

/-- A regular query preserves the canonical inverse denominator. -/
theorem safeInverseDen_of_regular (B : ℕ → ℕ → ℤ) (d : ℕ)
    (hB : (Matrix.of fun a b : Fin d => B a b).det ≠ 0) :
    safeInverseDen B d = inverseDen B d := ite_eq_left hB

/-- The total output denominator is always positive. -/
theorem safeInverseDen_pos (B : ℕ → ℕ → ℤ) (d : ℕ) : 0 < safeInverseDen B d := by
  unfold safeInverseDen
  split_ifs with hB
  · exact (inverseDen_pos_iff B d).2 hB
  · norm_num

/-- The total numerator retains the canonical binary magnitude budget on every branch. -/
theorem safeInverseNum_abs_le {B : ℕ → ℕ → ℤ} {d u v : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (i j : ℕ) :
    |safeInverseNum B d D i j| ≤ (2 : ℤ) ^ (v + d + inverseMinorExp d u + u) := by
  unfold safeInverseNum
  split_ifs with hregular
  · exact abs_inverseNum_le_two_pow hB D hD i hregular.2
  · simpa only [abs_zero] using (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) _)

/-- The total positive denominator retains the canonical minor bit budget, including default one. -/
theorem safeInverseDen_abs_le {B : ℕ → ℕ → ℤ} {d u : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) :
    |safeInverseDen B d| ≤ (2 : ℤ) ^ inverseMinorExp d u := by
  unfold safeInverseDen
  split_ifs
  · have hB' : ∀ a < d, ∀ b < d, |B a b| ≤ ((2 ^ u : ℕ) : ℤ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hB
    have hminor : (inverseMinorBound d (2 ^ u) : ℤ) ≤ (2 : ℤ) ^ inverseMinorExp d u := by
      exact_mod_cast inverseMinorBound_le_two_pow d u
    exact (abs_inverseDen_le hB').trans hminor
  · simpa only [abs_one] using (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2))

/-- The certified pivot guard is a uniform polynomial-time nonsingularity test. -/
theorem inverseNonsingular_fpPred {W D U V : List Bool → ℕ}
    {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (D z) (D z))
    (hB : ∀ z a, a < D z → ∀ b, b < D z → |B z a b| ≤ (2 : ℤ) ^ U z)
    (hwidth : ∀ z, inverseWordWidth (D z) (U z) (V z) ≤ W z) :
    FPPred fun z => (Matrix.of fun a b : Fin (D z) => B z a b).det ≠ 0 := by
  apply (inverseRegular_fpPred hW hD hX).of_iff
  intro z
  rw [hrep z]
  have hB' : ∀ a < D z, ∀ b < D z, |B z a b| ≤ ((2 ^ U z : ℕ) : ℤ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hB z
  exact inverseRegular_iff _ _ _ _ (abs_inverseBorder_le hB' 0 0)
    (inverseWordWidth_elimination (hwidth z))

/-- Every total inverse numerator fits the common working width. -/
theorem safeInverseNum_fits {B : ℕ → ℕ → ℤ} {d u v W : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (hwidth : inverseWordWidth d u v ≤ W) (i j : ℕ) :
    Fits W (safeInverseNum B d D i j) := by
  unfold safeInverseNum
  split_ifs with hregular
  · exact inverseWordWidth_num_fits hB D hD hwidth i hregular.2
  · exact fits_zero W

/-- Safe inverse numerators have uniform polynomial-time fixed-width outputs. -/
theorem safeInverseNum_wordFn {W D U V I J : List Bool → ℕ} {Scale : List Bool → ℤ}
    {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hScale : WordFn W Scale) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (D z) (D z))
    (hB : ∀ z a, a < D z → ∀ b, b < D z → |B z a b| ≤ (2 : ℤ) ^ U z)
    (hwidth : ∀ z, inverseWordWidth (D z) (U z) (V z) ≤ W z) :
    WordFn W fun z => safeInverseNum (B z) (D z) (Scale z) (I z) (J z) := by
  have hp := (inverseNonsingular_fpPred hW hD hX hrep hB hwidth).and (FPPred.lt hJ hD)
  have hraw := inverseNumStr_mem_FP hW hD hI hJ hScale hX
  apply mem_FP_of_eq (FPPred.ite_mem_FP hp hraw (WordFn.const hW 0))
  intro z
  unfold safeInverseNum
  dsimp only
  split_ifs with hz
  ·
    rw [hrep z]
    have hB' : ∀ a < D z, ∀ b < D z, |B z a b| ≤ ((2 ^ U z : ℕ) : ℤ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hB z
    exact inverseNumStr_matStr _ _ _ _ _ _ _ hz.2 hz.1
      (fun _ _ => abs_inverseBorder_le hB' _ _) (inverseWordWidth_elimination (hwidth z))
  · rfl


/-- Safe inverse denominators have uniform polynomial-time fixed-width outputs. -/
theorem safeInverseDen_wordFn {W D U V : List Bool → ℕ}
    {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (D z) (D z))
    (hB : ∀ z a, a < D z → ∀ b, b < D z → |B z a b| ≤ (2 : ℤ) ^ U z)
    (hwidth : ∀ z, inverseWordWidth (D z) (U z) (V z) ≤ W z) :
    WordFn W fun z => safeInverseDen (B z) (D z) := by
  have hp := inverseNonsingular_fpPred hW hD hX hrep hB hwidth
  have hraw := inverseDenStr_mem_FP hW hD hX
  apply mem_FP_of_eq (FPPred.ite_mem_FP hp hraw (WordFn.const hW 1))
  intro z
  unfold safeInverseDen
  dsimp only
  split_ifs with hz
  ·
    rw [hrep z]
    have hB' : ∀ a < D z, ∀ b < D z, |B z a b| ≤ ((2 ^ U z : ℕ) : ℤ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hB z
    exact inverseDenStr_matStr _ _ _ _ (abs_inverseBorder_le hB' 0 0)
      (inverseWordWidth_elimination (hwidth z)) hz
  · rfl

end LinearProgramming
