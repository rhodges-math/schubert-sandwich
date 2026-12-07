import SchubertSandwich.Paper.CertifiedMeshes
import SchubertSandwich.Paper.CompressionParameters

/-! # The prescribed mesh and enclosure error -/

namespace Sandwich

open CompactIncidence

/-- The selected reciprocal power satisfies the source-mesh cutoff. -/
theorem sourceMesh_spec (n s : ℕ) (hn : 2 ≤ n) :
    let h : ℝ := sourceMesh n s
    h = ((2 : ℝ) ^ sourcePrecision n s)⁻¹ ∧
      h ≤ 1 / (1000 * coordinateDimension n * ((coverBound n : ℝ) + 1)) :=
  ⟨sourceMesh_cast n s, (meshMargins (by omega : 0 < n) s).1⟩

/-- The evaluation tolerance is cubic in the side, and the affine tolerance is quadratic. -/
theorem meshChoice_spec :
  ∀ n s : ℕ,
    let K : ℝ := coverBound n
    let h : ℝ := sourceMesh n s
    let δ : ℝ := targetMesh n s
    let ε : ℝ := (predicateErrorNum n s : ℝ) / predicateDenominator n s
    δ = h ^ 3 ∧ ε = K * h ^ 2 / 4 := by
  intro n s
  dsimp only
  refine ⟨targetMesh_eq_sourceCube n s, ?_⟩
  have he := congrArg (fun q : ℚ => (q : ℝ)) (predicate_error_rational n s).symm
  simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] using he

/-- Including the fixed fields and all offsets gives the full description length. -/
theorem descriptionLength_spec (n p : ℕ) (hn : 2 ≤ n) :
    let d := coordinateDimension n
    let b := Nat.clog 2 (16 * d * (coverBound n + 1) ^ 2)
    let e := 3 * n * Nat.clog 2 (n + 1) + Nat.clog 2 (d ^ d) +
      Nat.clog 2 (2 * d) + d * b
    d * p + e + (d - 1) * 2 * p + (3 * p + 1) / 2 = 3 * d * p - p / 2 + e ∧
    shortSeedBits n p = 3 * d * p - p / 2 + e := by
  dsimp only
  let d := coordinateDimension n
  let e := descriptionOverhead n
  have hn' : 0 < n := by omega
  have hd : 1 ≤ d := coordinateDimension_pos hn'
  have hsel : Nat.clog 2 (2 * d) = Nat.clog 2 d + 1 := by
    have hdiv : (2 * d + 2 - 1) / 2 = d := by omega
    rw [Nat.clog_of_one_lt (by decide) (by omega), hdiv]
  have he : e = 3 * n * Nat.clog 2 (n + 1) + Nat.clog 2 (d ^ d) +
      Nat.clog 2 (2 * d) + d * Nat.clog 2 (16 * d * (coverBound n + 1) ^ 2) := by
    unfold e descriptionOverhead permutationFieldBits slotBits coefficientCap
      compressionOverhead slabWidthFactor
    rw [hsel]
    have hb : 2 * (8 * coordinateDimension n * (coverBound n + 1) ^ 2) =
        16 * d * (coverBound n + 1) ^ 2 := by dsimp [d]; ring
    rw [hb]
    change permutationFieldBits n + Nat.clog 2 (d ^ d) + Nat.clog 2 d + 1 +
      d * Nat.clog 2 (16 * d * (coverBound n + 1) ^ 2) = _
    unfold permutationFieldBits
    omega
  rw [← he]
  have hceil : (3 * p + 1) / 2 + p / 2 = 2 * p := by omega
  have hsplit : (d - 1) * (2 * p) + 2 * p = d * (2 * p) := by
    have hsuccessor : (d - 1).succ = d := Nat.sub_add_cancel hd
    rw [← Nat.succ_mul, hsuccessor]
  have htotal : d * p + e + (d - 1) * 2 * p + (3 * p + 1) / 2 + p / 2 =
      3 * d * p + e := by
    calc
      _ = d * p + e + ((d - 1) * (2 * p) + 2 * p) := by
        rw [Nat.mul_assoc (d - 1)]
        omega
      _ = _ := by rw [hsplit]; ring
  have hbits : shortSeedBits n p + p / 2 = 3 * d * p + e := shortSeedBits_add_half hn' p
  have hform := shortSeedBits_eq hn' p
  exact ⟨(Nat.add_right_cancel (htotal.trans hbits.symm)).trans hform, hform⟩

end Sandwich
