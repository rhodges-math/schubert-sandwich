import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.Shape
import SchubertSandwich.Paper.ConditionalDecoder.PhysicalQueryBounds

/-! # The compiled formula and its geometry size -/

noncomputable section

namespace Sandwich

open PolynomialSystems MvPolynomial

local notation "d[" n "]" => (2 * (n * n))

/-- The extra row variables fit the same polynomial geometry bound. -/
theorem squaredSlabFormula_geometry_le {ι : Type*} {n f : ℕ}
    (hn : 2 ≤ n) (hf : f ≤ d[n]) (p : TargetRationalProgram ι) (free : ι ≃ Fin f)
    (hsize : p.size ≤ (1 + 8 * f) * (512 * (n + 1) ^ 5))
    (q : TargetSlabAtomLabel p d[n] →
      MvPolynomial (Fin (squaredSlabVars f p.size d[n] + 1)) ℤ) :
    (squaredChartSlabFormula p free q).geometrySize 2 ≤ (n + 1) ^ 26 := by
  let N := n + 1
  let d := d[n]
  let F := squaredChartSlabFormula p free q
  have hN : 3 ≤ N := by dsimp only [N]; omega
  have hn' : 0 < N := by omega
  have hd : d + 1 ≤ N ^ 3 := by dsimp [d, N]; nlinarith [Nat.zero_le (n * n * n)]
  have hgate : p.size ≤ N ^ 16 := physicalChartGateSize_le hn hf hsize
  have hgeom : F.geometrySize 2 ≤ (6 * d + 1) * p.size + 6 * d ^ 2 + 21 * d + 14 * f + 9 := by
    have shape := squaredChartSlabFormula_shape p free q 0
    change F.shape 2 0 = _ at shape
    change quantifiedVariableCount (F.shape 2 0).blocks + (F.shape 2 0).atomCount +
      (F.shape 2 0).formulaSize + 2 + 1 ≤ _
    rw [shape]
    simp only [squaredSlabQueryShape, slabQueryShape, squaredSlabVars,
      quantifiedVariableCount, Nat.add_zero]
    change _ ≤ (6 * d[n] + 1) * p.size + 6 * d[n] ^ 2 + 21 * d[n] + 14 * f + 9
    ring_nf
    omega
  have hfree : 14 * f ≤ 14 * d := Nat.mul_le_mul_left _ hf
  have hcombined : p.size + d + 1 ≤ 2 * N ^ 16 := by
    have hdd := hd.trans (Nat.pow_le_pow_right hn' (by decide : 3 ≤ 16))
    omega
  calc
    F.geometrySize 2 ≤ 64 * (p.size + d + 1) * (d + 1) := by
      refine hgeom.trans ?_
      refine (Nat.add_le_add_right (Nat.add_le_add_left hfree _) 9).trans ?_
      nlinarith [Nat.zero_le (p.size * d), Nat.zero_le (d * d)]
    _ ≤ 64 * (2 * N ^ 16) * N ^ 3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hcombined) hd
    _ = 128 * N ^ (16 + 3) := by rw [pow_add]; ring
    _ ≤ N ^ 26 := by
      rw [show 26 = 7 + (16 + 3) by decide, pow_add N 7 (16 + 3)]
      exact Nat.mul_le_mul_right _ ((by decide : 128 ≤ 3 ^ 7).trans (Nat.pow_le_pow_left hN _))

end Sandwich
