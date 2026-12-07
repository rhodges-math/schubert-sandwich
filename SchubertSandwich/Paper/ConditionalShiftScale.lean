import SchubertSandwich.Paper.ConditionalShiftIntervals
import SchubertSandwich.Paper.ConditionalTargetCounting
import SchubertSandwich.Paper.DyadicCubeContraction

/-! # Shift count and mesh for the regular-target verifier -/

noncomputable section

namespace Sandwich

open CompactIncidence

/-- The fixed-width shift address can encode the least power of two above the dimension. -/
def shiftedGridBits (d : ℕ) : ℕ := Nat.clog 2 (d + 1)

/-- The least power of two strictly larger than the source dimension. -/
def shiftedGridCount (d : ℕ) : ℕ := 2 ^ shiftedGridBits d

/-- There is a shift left after excluding one per coordinate, and iteration over
all shifts has linear cost in the dimension. -/
theorem shiftedGridCount_spec {d : ℕ} (hd : 0 < d) :
    d < shiftedGridCount d ∧ shiftedGridCount d ≤ 2 * d ∧
      (∀ b, d < 2 ^ b → shiftedGridBits d ≤ b) := by
  have hpos : 0 < shiftedGridBits d := Nat.clog_pos (by decide) (by omega)
  have hpred : 2 ^ (shiftedGridBits d - 1) ≤ d :=
    Nat.lt_succ_iff.mp (Nat.pow_pred_clog_lt_self (by decide) (by omega))
  have hsucc : shiftedGridBits d - 1 + 1 = shiftedGridBits d := by omega
  refine ⟨Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) (d + 1)), ?_, ?_⟩
  · unfold shiftedGridCount
    rw [← hsucc, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hpred
  · intro b hb
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.succ_le_of_lt hb)

/-- The integer scale in the upper bound for the side length of the shifted mesh. -/
def shiftedMeshScale (d : ℕ) : ℕ :=
  1000 * shiftedGridCount d * d * (10 ^ 6 * d ^ 3 + 1)

/-- The least exponent with a side length meeting the shifted mesh bound. -/
def shiftedMeshExponent (d : ℕ) (τ : ℝ) : ℕ :=
  sInf {k : ℕ | targetRadix k ≤ τ / (shiftedMeshScale d : ℝ)}

/-- At a positive dyadic radius the exponent search has a feasible upper bound. -/
theorem shiftedMeshExponent_spec {d : ℕ} (hd : 0 < d) (p : TargetDyadicPair d)
    (hτ : 0 < p.radius) :
    let b := shiftedMeshExponent d p.radius
    targetRadix b ≤ p.radius / (shiftedMeshScale d : ℝ) ∧
      (∀ k : ℕ, targetRadix k ≤ p.radius / (shiftedMeshScale d : ℝ) → b ≤ k) ∧
      b ≤ p.radiusExponent + Nat.clog 2 (shiftedMeshScale d) := by
  let M := shiftedMeshScale d
  have hM : 0 < (M : ℝ) := by dsimp [M, shiftedMeshScale, shiftedGridCount]; positivity
  have hp : 1 ≤ p.radiusNum := by
    by_contra h
    have hz : p.radiusNum = 0 := by omega
    simp [TargetDyadicPair.radius, hz] at hτ
  have hpow : (M : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 M := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) M
  have hbound : targetRadix (p.radiusExponent + Nat.clog 2 M) ≤ p.radius / (M : ℝ) := by
    rw [show targetRadix (p.radiusExponent + Nat.clog 2 M) =
      targetRadix p.radiusExponent * targetRadix (Nat.clog 2 M) by
      simp only [targetRadix, pow_add, mul_inv_rev, mul_comm]]
    calc
      _ ≤ targetRadix p.radiusExponent * (M : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hM hpow) (targetRadix_pos _).le
      _ ≤ p.radius / (M : ℝ) := by
        rw [div_eq_mul_inv, TargetDyadicPair.radius]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (targetRadix_pos _).le (by exact_mod_cast hp)) (by positivity)
  let S := {k | targetRadix k ≤ p.radius / (M : ℝ)}
  have hb : p.radiusExponent + Nat.clog 2 M ∈ S := hbound
  exact ⟨csInf_mem ⟨_, hb⟩, fun _ hk => csInf_le' (s := S) hk, csInf_le' hb⟩

private theorem shiftedMeshScale_cast (n : ℕ) :
    (shiftedMeshScale (coordinateDimension n) : ℝ) =
      1000 * shiftedGridCount (coordinateDimension n) * (coordinateDimension n) *
        ((coverBound n : ℝ) + 1) := by
  simp only [shiftedMeshScale, coverBound, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one]

/-- The shifted mesh meets the source mesh bound of Section 4.1. -/
theorem shiftedMesh_admissible {n b : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : τ ≤ 1)
    (hsmall : targetRadix b ≤ τ / (shiftedMeshScale (coordinateDimension n) : ℝ)) :
    DyadicMeshAdmissible n b := by
  let d := coordinateDimension n
  let m := shiftedGridCount d
  have hd : 0 < d := by dsimp [d, coordinateDimension]; positivity
  have hmp : 0 < m := by dsimp [m, shiftedGridCount]; positivity
  have hm : 1 ≤ (m : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hmp
  have hM : 0 < (1000 : ℝ) * d * ((coverBound n : ℝ) + 1) := by positivity
  have hden : (1000 : ℝ) * d * ((coverBound n : ℝ) + 1) ≤
      (shiftedMeshScale d : ℝ) := by
    rw [shiftedMeshScale_cast]
    convert mul_le_mul_of_nonneg_right hm hM.le using 1 <;> ring
  change (dyadicCubeSide b : ℝ) ≤ 1 / (1000 * (d : ℝ) * ((coverBound n : ℝ) + 1))
  simp only [dyadicCubeSide, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat]
  exact hsmall.trans ((div_le_div_of_nonneg_right hτ (hM.trans_le hden).le).trans
    (one_div_le_one_div_of_le hM hden))

/-- Equation (6.4) controls the inverse test for any shifted cube at the chosen mesh. -/
theorem shiftedScale_spec {n b : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : targetRadix b ≤ τ / (shiftedMeshScale (coordinateDimension n) : ℝ)) :
    let d := (coordinateDimension n : ℝ)
    let m := (shiftedGridCount (coordinateDimension n) : ℝ)
    let K := (coverBound n : ℝ)
    let h := targetRadix b
    (2 * d / τ) * (h ^ 3 + K * h) ≤ (2 * d / τ) * (1 + K) * h ∧
      (2 * d / τ) * (1 + K) * h ≤ 1 / (500 * m) ∧ 1 / (500 * m) < 1 / (4 * m) := by
  dsimp only
  let d := (coordinateDimension n : ℝ)
  let m := (shiftedGridCount (coordinateDimension n) : ℝ)
  let K := (coverBound n : ℝ)
  let h := targetRadix b
  have hd : 0 < d := by dsimp [d, coordinateDimension]; positivity
  have hm : 0 < m := by dsimp [m, shiftedGridCount]; positivity
  have hK : 0 < 1 + K := by dsimp [K]; positivity
  have hh : 0 < h := targetRadix_pos _
  have hh₁ : h ≤ 1 := by
    dsimp only [h, targetRadix]
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ (by norm_num)
  have hh₃ : h ^ 3 ≤ h := by
    calc
      h ^ 3 = h * (h * h) := by ring
      _ ≤ h * (1 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hh₁ hh₁ hh.le zero_le_one) hh.le
      _ = h := by ring
  change (2 * d / τ) * (h ^ 3 + K * h) ≤ (2 * d / τ) * (1 + K) * h ∧
    (2 * d / τ) * (1 + K) * h ≤ 1 / (500 * m) ∧ 1 / (500 * m) < 1 / (4 * m)
  refine ⟨?_, ?_, one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh₃]) (by positivity)
  · rw [shiftedMeshScale_cast] at hsmall
    change h ≤ τ / (1000 * m * d * (K + 1)) at hsmall
    have hK' : 0 < K + 1 := by linarith only [hK]
    calc
      _ ≤ (2 * d / τ) * (1 + K) * (τ / (1000 * m * d * (K + 1))) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = 1 / (500 * m) := by
        field_simp [hτ.ne', hd.ne', hm.ne', hK'.ne']
        ring

end Sandwich
