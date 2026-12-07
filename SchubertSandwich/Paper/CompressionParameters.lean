import SchubertSandwich.Paper.ParameterBounds

/-! # Short codes for discrepant target seeds

Each description stores the permutations, source cube, slot and slab selectors.
Nonpivot offsets use twice the source exponent plus a guard. The pivot offset
uses the ceiling of three halves of the exponent plus that guard.
-/

namespace Sandwich

/-- The width of each nonpivot displacement from the first grid point. -/
def ordinaryOffsetBits (n p : ℕ) : ℕ := 2 * p + compressionOverhead n

/-- The width of the pivot displacement from the first grid point in the slab. -/
def pivotOffsetBits (n p : ℕ) : ℕ := (3 * p + 1) / 2 + compressionOverhead n

/-- The permutation fields, full witness, slab selectors, and target-grid offsets. -/
def shortSeedBits (n p : ℕ) : ℕ :=
  permutationFieldBits n + coordinateDimension n * p + slotBits n +
    (coordinateDimension n - 1) * ordinaryOffsetBits n p + pivotOffsetBits n p +
      Nat.clog 2 (coordinateDimension n) + 1

/-- The offset guard affords a factor strictly larger than the pivot-width coefficient. -/
theorem slabWidthFactor_lt_two_pow (n : ℕ) :
    slabWidthFactor n < 2 ^ compressionOverhead n := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (2 * slabWidthFactor n)
  by_cases hz : slabWidthFactor n = 0
  · rw [hz]
    exact Nat.two_pow_pos _
  · change 2 * slabWidthFactor n ≤ 2 ^ compressionOverhead n at h
    omega

/-- Adding half the source exponent exposes every fixed-width description field. -/
theorem shortSeedBits_add_half {n : ℕ} (hn : 0 < n) (p : ℕ) :
    shortSeedBits n p + p / 2 =
      3 * coordinateDimension n * p + descriptionOverhead n := by
  let d := coordinateDimension n
  let a := ordinaryOffsetBits n p
  let b := pivotOffsetBits n p
  let c := permutationFieldBits n + slotBits n + Nat.clog 2 d + 1
  have hd : 1 ≤ d := coordinateDimension_pos hn
  have hlast : b + p / 2 = a := by
    dsimp [a, b, ordinaryOffsetBits, pivotOffsetBits]
    omega
  have hshape : shortSeedBits n p = c + d * p + (d - 1) * a + b := by
    dsimp [shortSeedBits, c, d, a, b]
    ring
  rw [hshape]
  calc
    _ = c + d * p + ((d - 1) * a + (b + p / 2)) := by omega
    _ = c + d * p + d * a := by
      have hd' : (d - 1).succ = d := Nat.sub_add_cancel hd
      rw [hlast, ← Nat.succ_mul, hd']
    _ = _ := by
      dsimp [a, c, ordinaryOffsetBits, descriptionOverhead, d]
      ring

/-- The full description has three exponents per coordinate minus half an exponent. -/
theorem shortSeedBits_eq {n : ℕ} (hn : 0 < n) (p : ℕ) :
    shortSeedBits n p =
      3 * coordinateDimension n * p - p / 2 + descriptionOverhead n := by
  have h := shortSeedBits_add_half hn p
  have hd := Nat.le_mul_of_pos_left p (coordinateDimension_pos hn)
  have hb : p / 2 ≤ 3 * coordinateDimension n * p := by
    calc
      _ ≤ p := Nat.div_le_self _ _
      _ ≤ coordinateDimension n * p := hd
      _ ≤ 3 * (coordinateDimension n * p) := Nat.le_mul_of_pos_left _ (by decide)
      _ = _ := by ring
  omega

/-- The seed width is three mesh exponents per coordinate, minus the box exponent. -/
theorem seedLength_add_sideExponent (n s : ℕ) :
    seedLength n s + coordinateDimension n * (Nat.clog 2 (100 * n) - 1) =
      3 * coordinateDimension n * sourcePrecision n s := by
  let d := coordinateDimension n
  let p := sourcePrecision n s
  let e := Nat.clog 2 (100 * n) - 1
  have he : e ≤ 3 * p := targetSideExponent_le_targetPrecision n s
  change d * (3 * p - e) + d * e = 3 * d * p
  rw [← Nat.mul_add, Nat.sub_add_cancel he]
  ring

/-- The least mesh exponent saves the requested number of bits after all fields are stored. -/
theorem shortSeedBits_saving {n : ℕ} (hn : 0 < n) (s : ℕ) :
    shortSeedBits n (sourcePrecision n s) + s ≤ seedLength n s := by
  have hlen := seedLength_add_sideExponent n s
  have hshort := shortSeedBits_add_half hn (sourcePrecision n s)
  have hmargin := (sourcePrecision_admissible n s).2.2.2
  omega

end Sandwich
