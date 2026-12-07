import SchubertSandwich.CompactIncidence.UnitaryTargets

/-! # Open charts in the pair of unitary groups

The positive Hermitian section identifies a real box with an open unitary
neighborhood. Every right translate of this section is again such a chart.
-/

noncomputable section

namespace CompactIncidence

open Set
open scoped Matrix.Norms.Frobenius

/-- The ambient matrices of a pair of unitary group elements. -/
def unitaryPairMatrices {n : ℕ} (G : UnitaryPair n) :
    Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ :=
  (G.1.val, G.2.val)

/-- Forgetting the unitary membership proofs is continuous. -/
theorem continuous_unitaryPairMatrices {n : ℕ} : Continuous (unitaryPairMatrices (n := n)) :=
  ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

/-- The value of the positive unitary section at its center is the identity pair. -/
@[simp] theorem positiveUnitaryChart_zero {n : ℕ} (hn : 0 < n) :
    positiveUnitaryChart hn ⟨0, zero_mem_targetBox n⟩ = 1 := by
  have hu : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    Submonoid.one_mem _
  have h := (positiveTargetChart_gated_iff hn (zero_mem_targetBox n) hu hu).mp
    ⟨targetCoords_identity, by
      rw [squaredIdentityDistance_one, zero_add]
      norm_num⟩
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h.symm))
    (Subtype.ext (congrArg Prod.snd h.symm))

/-- The range of a positive target chart is the box with the squared-distance cutoff. -/
theorem range_positiveUnitaryChart {n : ℕ} (hn : 0 < n) :
    range (positiveUnitaryChart hn) = {G | targetCoords (unitaryPairMatrices G) ∈ targetBox n ∧
      squaredIdentityDistance G.1.val + squaredIdentityDistance G.2.val < (1 / 2 : ℝ)} := by
  ext G
  constructor
  · rintro ⟨y, rfl⟩
    change targetCoords (positiveTargetChart y.val) ∈ targetBox n ∧
      squaredIdentityDistance (positiveTargetChart y.val).1 +
        squaredIdentityDistance (positiveTargetChart y.val).2 < (1 / 2 : ℝ)
    rw [targetCoords_positiveTargetChart]
    exact ⟨y.property, (positiveTargetChart_marker_small hn y.property).trans (by norm_num)⟩
  · intro hg
    let y : targetBox n := ⟨targetCoords (unitaryPairMatrices G), hg.1⟩
    have h := (positiveTargetChart_gated_iff hn y.property G.1.prop G.2.prop).mp ⟨rfl, hg.2⟩
    exact ⟨y, Prod.ext (Subtype.ext (congrArg Prod.fst h.symm))
      (Subtype.ext (congrArg Prod.snd h.symm))⟩

/-- The box chart has open range in the full unitary pair group. -/
theorem isOpen_range_positiveUnitaryChart {n : ℕ} (hn : 0 < n) :
    IsOpen (range (positiveUnitaryChart hn)) := by
  rw [range_positiveUnitaryChart hn]
  have hmarker : Continuous (fun G : UnitaryPair n =>
      squaredIdentityDistance G.1.val + squaredIdentityDistance G.2.val) :=
    ((contDiff_squaredIdentityDistance 0).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).add
      ((contDiff_squaredIdentityDistance 0).continuous.comp
        (continuous_subtype_val.comp continuous_snd))
  exact ((isOpen_targetBox n).preimage
    ((contDiff_targetCoords 0).continuous.comp continuous_unitaryPairMatrices)).inter
    (isOpen_lt hmarker continuous_const)

/-- Every translated positive chart has open range. -/
theorem isOpen_range_positiveUnitaryChart_mul {n : ℕ} (hn : 0 < n) (G : UnitaryPair n) :
    IsOpen (range fun y => positiveUnitaryChart hn y * G) := by
  change IsOpen (range ((Homeomorph.mulRight G) ∘ positiveUnitaryChart hn))
  rw [range_comp]
  exact (Homeomorph.mulRight G).isOpenMap _ (isOpen_range_positiveUnitaryChart hn)

end CompactIncidence
