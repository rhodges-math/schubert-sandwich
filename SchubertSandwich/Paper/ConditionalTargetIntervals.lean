import SchubertSandwich.Paper.ConditionalTargetCharts
import SchubertSandwich.Paper.ConditionalTargetDigits

/-! # A projected interval with one free output coordinate -/

noncomputable section

namespace Sandwich

open CompactIncidence Schubert.FinPermutation
open scoped BigOperators

local notation "d[" n "]" => (2 * (n * n))

/-- The closed ranges of the fixed coordinates and the normal magnitudes. -/
structure TargetSlab (d : ℕ) where
  /-- The output coordinate with no prescribed range. -/
  pivot : Fin d
  /-- The centers of the other output ranges. -/
  center : Fin d → ℝ
  /-- The half widths of the other output ranges. -/
  halfWidth : Fin d → ℝ
  /-- Lower bounds on the normal magnitudes. -/
  lower : Fin d → ℝ
  /-- Upper bounds on the normal magnitudes. -/
  upper : Fin d → ℝ

/-- The prescribed ranges have nonnegative widths and the pivot has a positive bound. -/
def TargetSlab.Valid {d : ℕ} (box : TargetSlab d) : Prop :=
  (∀ i, 0 ≤ box.halfWidth i ∧ 0 ≤ box.lower i ∧
    box.lower i ≤ box.upper i ∧ box.upper i ≤ 1) ∧ 0 < box.lower box.pivot

/-- The component width bound in terms of the pivot magnitude and other widths. -/
def TargetSlab.widthBound {d : ℕ} (box : TargetSlab d) (C τ : ℝ) : ℝ :=
  (C / box.lower box.pivot) *
    (τ + ∑ i ∈ Finset.univ.erase box.pivot, box.upper i * box.halfWidth i)

/-- The score of a coordinate at the given one-based table position. -/
def targetScore {d : ℕ} (m : Fin d → ℕ) (s : ℕ) (i : Fin d) : ℕ :=
  m i + targetCoordinateNumber i * s

/-- The coordinates in increasing score order, with index breaking ties. -/
def targetScoreOrder {d : ℕ} (m : Fin d → ℕ) (s : ℕ) : List (Fin d) :=
  (List.finRange d).mergeSort
    (fun i j => d * targetScore m s i + i.val ≤ d * targetScore m s j + j.val)

/-- The gap between the second and first scores. -/
def targetScoreGap {d : ℕ} (m : Fin d → ℕ) (s : ℕ) : ℕ :=
  match targetScoreOrder m s with
  | j :: i :: _ => targetScore m s i - targetScore m s j
  | _ => 0

/-- The prefix ranges and normal-magnitude bins used to read at the pivot. -/
def targetPrefixSlab {d L : ℕ} (b s : ℕ) (a : Fin L → Bool)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (j : Fin d) : TargetSlab d where
  pivot := j
  center i := targetPrefix b (targetCoordinateNumber i) s a
  halfWidth i := 3 * targetRadix b ^ (targetCoordinateNumber i * s)
  lower i := if (m i).val < targetRadiusExponent d L
    then targetRadix b ^ ((m i).val + 1) else 0
  upper i := targetRadix b ^ (m i).val

/-- The width using the score gap, with a signed exponent on the dyadic radix. -/
def targetGapWidth (b K m j s g : ℕ) : ℝ :=
  targetRadix b ^ (((min (K - m) (j * s + g) : ℕ) : ℤ) - 2)

/-- The component containing the current output coordinate has the gap width. -/
def TargetGapEstimate : Prop := by
  classical
  exact ∀ {n L b s : ℕ}, 2 ≤ n → 2 ≤ L → 0 < b → 1 ≤ s → s ≤ L →
    ∀ (a : Fin L → Bool) (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
      (j : Fin d[n]),
    j ∈ (targetScoreOrder (fun i => (m i).val) s).head? →
    ∀ (C : ℕ), 3 * (d[n] + 1) * C ≤ 2 ^ b →
    let K := targetRadiusExponent d[n] L
    let τ := encodedTargetRadius b d[n] L
    let box := targetPrefixSlab b s a m j
    let g := targetScoreGap (fun i => (m i).val) s
    (m j).val < K →
    ∀ p q : ℝ, q - p ≤ box.widthBound C τ →
      q - p ≤ targetGapWidth b K (m j).val (targetCoordinateNumber j) s g

end Sandwich
