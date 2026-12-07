import SchubertSandwich.Paper.ConditionalDecoder.PacketSlabGeometry

/-! # The advice indices and the indexed geometry have one rank-dependent bound -/

noncomputable section

namespace Sandwich

open PolynomialSystems MvPolynomial

local notation "d[" n "]" => (2 * (n * n))

/-- A bounded circuit followed by its exact tangent sweep has polynomial size in rank. -/
theorem physicalChartGateSize_le {n f size : ℕ} (hn : 2 ≤ n) (hf : f ≤ d[n])
    (hsize : size ≤ (1 + 8 * f) * (512 * (n + 1) ^ 5)) :
    size ≤ (n + 1) ^ 16 := by
  let N := n + 1
  have hn' : 3 ≤ N := by dsimp only [N]; omega
  have hlow : 512 ≤ N ^ 6 := (by decide : 512 ≤ 3 ^ 6).trans (Nat.pow_le_pow_left hn' 6)
  have hfactor : 1 + 8 * f ≤ N ^ 5 := by
    have hm : 1 + 8 * f ≤ 17 * N ^ 2 := by
      have hs : 8 * f ≤ 8 * d[n] := Nat.mul_le_mul_left _ hf
      dsimp only [N]
      nlinarith
    calc
      _ ≤ 17 * N ^ 2 := hm
      _ ≤ N ^ 3 * N ^ 2 := Nat.mul_le_mul_right _ ((by decide : 17 ≤ 3 ^ 3).trans
        (Nat.pow_le_pow_left hn' 3))
      _ = N ^ 5 := by rw [← pow_add]
  calc
    size ≤ (1 + 8 * f) * (512 * N ^ 5) := hsize
    _ ≤ N ^ 5 * (N ^ 6 * N ^ 5) := Nat.mul_le_mul hfactor (Nat.mul_le_mul_right _ hlow)
    _ = (n + 1) ^ 16 := by rw [← pow_add, ← pow_add]

end Sandwich
