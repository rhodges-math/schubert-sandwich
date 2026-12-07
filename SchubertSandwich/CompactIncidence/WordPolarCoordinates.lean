import SchubertSandwich.CompactIncidence.PolarParameterSpace
import SchubertSandwich.CompactIncidence.WordCoordinatesSpec

/-! # Reduced-word flags with genuine circle angles

Closed disk coverage yields the word image. Rank recovery in an ascending
last step gives uniqueness for the complex disk parameters, then the polar
ratio recovers the radius and the angle modulo a full turn.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties SchubertIntersections Schubert.FinPermutation RationalRotations Set

/-- The radial and angular families for the rotations of one word. -/
abbrev WordPolarParameters (k : ℕ) :=
  (Fin k → Icc (0 : ℝ) 1) × UnitAddTorus (Fin k)

/-- Evaluate the flag of a word at its radius–angle pairs. -/
def rotationWordPolarFlag {n k : ℕ} (word : Fin k → Fin (n - 1))
    (p : WordPolarParameters k) : CoordinateFlag ℂ n :=
  diskWordFlag word fun i => (p.1 i : ℝ) * unitPhase (normalizedAngle (p.2 i))

/-- The closed polar word covers its Schubert variety, all positive radii give its open cell,
and an interior point of the radial block is uniquely determined by the represented flag. -/
theorem rotationWordPolarFlag_spec {n : ℕ} (hn : 2 ≤ n) (word : List (Fin (n - 1)))
    (hred : length
      (applyRightAdjacentWord (word.map adjacentPositionOfIndex) (Equiv.refl (Fin n))) =
      word.length) :
    let σ := applyRightAdjacentWord (word.map adjacentPositionOfIndex) (Equiv.refl (Fin n))
    range (rotationWordPolarFlag word.get) = schubertSet σ ∧
    (∀ p : WordPolarParameters word.length, (∀ i, 0 < (p.1 i : ℝ)) →
      rotationWordPolarFlag word.get p ∈ range (cellFlag (R := ℂ) σ)) ∧
    InjOn (rotationWordPolarFlag word.get) {p | ∀ i, (p.1 i : ℝ) ∈ Ioo 0 1} := by
  let σ := applyRightAdjacentWord (word.map adjacentPositionOfIndex) (Equiv.refl (Fin n))
  obtain ⟨himage, hcell, _, huniq⟩ := wordCoordinates_spec.1 n hn word hred
  let disks := fun p : WordPolarParameters word.length => fun i =>
    ((p.1 i : ℝ) : ℂ) * unitPhase (normalizedAngle (p.2 i))
  have hnorm (p : WordPolarParameters word.length) (i : Fin word.length) :
      ‖disks p i‖ = (p.1 i : ℝ) :=
    norm_polar_parameter (p.1 i).property.1 _
  refine ⟨?_, ?_, ?_⟩
  · rw [← himage]
    ext F
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨disks p, fun i => (hnorm p i).trans_le (p.1 i).property.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      let p : WordPolarParameters word.length :=
        (fun i => ⟨‖z i‖, ⟨norm_nonneg _, hz i⟩⟩,
          fun i => (polarAngle (z i) : UnitAddCircle))
      refine ⟨p, congrArg (diskWordFlag word.get) ?_⟩
      funext i
      change (‖z i‖ : ℂ) * unitPhase (normalizedAngle (polarAngle (z i) : UnitAddCircle)) = z i
      rw [unitPhase_normalizedAngle_coe]
      exact norm_mul_exp_polarAngle (z i)
  · intro p hp
    apply hcell (disks p)
    intro i
    rw [← norm_pos_iff, hnorm p i]
    exact ⟨hp i, (p.1 i).property.2⟩
  · intro p hp q hq heq
    obtain ⟨hr, hθ⟩ := huniq (fun i => (p.1 i : ℝ)) (fun i => normalizedAngle (p.2 i))
      (fun i => (q.1 i : ℝ)) (fun i => normalizedAngle (q.2 i))
      (fun i => ⟨(hp i).1, (hp i).2, normalizedAngle_mem _⟩)
      (fun i => ⟨(hq i).1, (hq i).2, normalizedAngle_mem _⟩) heq
    refine Prod.ext (funext fun i => Subtype.ext (congrFun hr i)) ?_
    funext i
    have h := congrArg (fun θ : ℝ => (θ : UnitAddCircle)) (congrFun hθ i)
    simpa only [circle_normalizedAngle] using h

end CompactIncidence
