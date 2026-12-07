import SchubertSandwich.RealAlgebraicSets.PathBoundGrowth

/-! # Uniform rank exponents for algebraic interval lengths -/

namespace Sandwich

open RealAlgebraicSets

/-- The path length, rescaling and component count fit a single power of two with a
rank-power exponent. -/
theorem targetSlab_factors_le {n d dim degree power constant : ℕ}
    (hn : 2 ≤ n) (hp : 1 ≤ power) (hd : d ≤ n ^ power)
    (hDim : dim ≤ n ^ power) (hDegree : degree ≤ n ^ power) :
    (2 * max degree 1) ^ dim * (dim + 1) * (d ^ 2 + 1) *
      roadmapPathBound dim degree constant ≤
      2 ^ (n ^ (max (2 * power + 3) (2 * power * constant) + 1)) := by
  let N := n ^ power
  have hN : 2 ≤ N := hn.trans (by
    unfold N
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n) hp)
  have hm : max degree 1 ≤ N := max_le hDegree (by omega)
  have hroad : roadmapPathBound dim degree constant ≤ 2 ^ (n ^ (2 * power * constant)) := by
    apply roadmapPathBound_le_pow
    have h := Nat.pow_le_pow_left
      (Nat.mul_le_mul (max_le hN hDegree) (max_le hN hDim)) constant
    change _ ≤ (n ^ power * n ^ power) ^ constant at h
    rwa [← pow_add, ← two_mul, ← pow_mul] at h
  have hC : (2 * max degree 1) ^ dim ≤ 2 ^ (2 * max degree 1 * dim) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le dim
  have hDim' : dim + 1 ≤ 2 ^ (dim + 1) := Nat.lt_two_pow_self.le
  have hd' : d ^ 2 + 1 ≤ 2 ^ (d ^ 2 + 1) := Nat.lt_two_pow_self.le
  have hSquare : d ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hd _
  have hCount : 2 * max degree 1 * dim ≤ 2 * N ^ 2 := by
    simpa only [pow_two, Nat.mul_assoc] using (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hm hDim))
  have hN2 : N ≤ N ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < N) (by decide : 1 ≤ 2)
  have hSmall : 2 * max degree 1 * dim + (dim + 1) + (d ^ 2 + 1) ≤ n ^ (2 * power + 3) := by
    have hn3 : 6 ≤ n ^ 3 := (by decide : 6 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hn 3)
    calc
      _ ≤ 6 * N ^ 2 := by
        omega
      _ ≤ n ^ 3 * N ^ 2 := Nat.mul_le_mul_right _ hn3
      _ = _ := by unfold N; rw [← pow_mul, ← pow_add]; congr 1; omega
  let a := max (2 * power + 3) (2 * power * constant)
  have hP : 2 * power + 3 ≤ a := le_max_left _ _
  have hR : 2 * power * constant ≤ a := le_max_right _ _
  have hE : 2 * max degree 1 * dim + (dim + 1) + (d ^ 2 + 1) +
      n ^ (2 * power * constant) ≤ n ^ (a + 1) := by
    calc
      _ ≤ n ^ a + n ^ a := Nat.add_le_add
        (hSmall.trans (Nat.pow_le_pow_right (by omega) hP))
        (Nat.pow_le_pow_right (by omega) hR)
      _ = n ^ a * 2 := (Nat.mul_two _).symm
      _ ≤ n ^ a * n := Nat.mul_le_mul_left _ hn
      _ = n ^ (a + 1) := (pow_succ _ _).symm
  calc
    _ ≤ 2 ^ (2 * max degree 1 * dim) * 2 ^ (dim + 1) * (2 ^ (d ^ 2 + 1)) *
        2 ^ (n ^ (2 * power * constant)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hC hDim') hd') hroad
    _ = 2 ^ (2 * max degree 1 * dim + (dim + 1) + (d ^ 2 + 1) +
        n ^ (2 * power * constant)) := by simp only [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hE

end Sandwich
