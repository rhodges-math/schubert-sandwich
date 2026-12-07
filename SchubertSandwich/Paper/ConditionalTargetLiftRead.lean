import SchubertSandwich.Paper.ConditionalTargetLiftSlab

/-! # The cleared inequalities read exactly the original chart bounds -/

noncomputable section

namespace Sandwich

open MvPolynomial RealAlgebraicSets Set
open scoped BigOperators

variable {ι : Type*} {d : ℕ} (p : TargetRationalProgram ι)

attribute [local irreducible] targetSlabWeak targetSlabRow

local notation "W" => TargetSlabWires (d := d) p

private abbrev upperNormalBound : Fin 3 := (0 : Fin 2).succ
private abbrev offsetBound : Fin 3 := (0 : Fin 1).succ.succ

/-- The weak polynomial constraints are exactly the coordinate, normal and action bounds. -/
theorem targetSlabWeak_iff (lo : ι → ℝ) (box : TargetSlab d) (hbox : box.Valid)
    (Dout : Fin d → ι → Fin p.size) (τ : ℝ) (z : W → ℝ) :
    (∀ k, 0 ≤ aeval z (targetSlabWeak p lo box Dout τ k)) ↔
      (fun i => z (.inl (.inl i))) ∈ Icc lo 1 ∧
      (∀ j, |aeval z (targetSlabRow p Dout j)| ≤ (d : ℝ) * τ) ∧
      (∀ i, box.lower i ≤ |z (.inl (.inr (.inl i)))| ∧
        |z (.inl (.inr (.inl i)))| ≤ box.upper i) ∧
      ∀ i, |z (.inl (.inr (.inr i)))| ≤ 1 := by
  have hlo (j : ι) :
      0 ≤ aeval z (targetSlabWeak p lo box Dout τ (.inl (j, false))) ↔
        lo j ≤ z (.inl (.inl j)) := by simp [targetSlabWeak, sub_nonneg]
  have hhi (j : ι) :
      0 ≤ aeval z (targetSlabWeak p lo box Dout τ (.inl (j, true))) ↔
        z (.inl (.inl j)) ≤ 1 := by simp [targetSlabWeak, sub_nonneg]
  have hrowLo (j : ι) :
      0 ≤ aeval z (targetSlabWeak p lo box Dout τ (.inr (.inl (j, false)))) ↔
        -((d : ℝ) * τ) ≤ aeval z (targetSlabRow p Dout j) := by
    simp only [targetSlabWeak, Bool.false_eq_true, ite_false, map_add, aeval_C,
      Algebra.algebraMap_self_apply]
    exact neg_le_iff_add_nonneg'.symm
  have hrowHi (j : ι) :
      0 ≤ aeval z (targetSlabWeak p lo box Dout τ (.inr (.inl (j, true)))) ↔
        aeval z (targetSlabRow p Dout j) ≤ (d : ℝ) * τ := by simp [targetSlabWeak, sub_nonneg]
  have hnormLo (i : Fin d) :
      0 ≤ aeval z (targetSlabWeak p lo box Dout τ (.inr (.inr (i, 0)))) ↔
        box.lower i ≤ |z (.inl (.inr (.inl i)))| := by
    simp only [targetSlabWeak, Fin.cases_zero, map_sub, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_self_apply, sub_nonneg, sq_le_sq, abs_of_nonneg (hbox.1 i).2.1]
  have hnormHi (i : Fin d) :
      0 ≤ aeval z (targetSlabWeak p lo box Dout τ (.inr (.inr (i, upperNormalBound)))) ↔
        |z (.inl (.inr (.inl i)))| ≤ box.upper i := by
    have hn : 0 ≤ box.upper i := (hbox.1 i).2.1.trans (hbox.1 i).2.2.1
    simp only [targetSlabWeak, Fin.cases_succ, Fin.cases_zero, map_sub, map_pow,
      aeval_X, aeval_C, Algebra.algebraMap_self_apply, sub_nonneg, sq_le_sq, abs_of_nonneg hn]
  have hoff (i : Fin d) :
      0 ≤ aeval z (targetSlabWeak p lo box Dout τ (.inr (.inr (i, offsetBound)))) ↔
        |z (.inl (.inr (.inr i)))| ≤ 1 := by
    have h : z (.inl (.inr (.inr i))) ^ 2 ≤ (1 : ℝ) ^ 2 ↔
        |z (.inl (.inr (.inr i)))| ≤ 1 := by rw [sq_le_sq, abs_one]
    simpa only [targetSlabWeak, Fin.cases_succ, map_sub, map_one, map_pow, aeval_X,
      sub_nonneg, one_pow] using h
  constructor
  · intro h
    refine ⟨⟨fun j => (hlo j).mp (h _), fun j => (hhi j).mp (h _)⟩,
      fun j => abs_le.mpr ⟨(hrowLo j).mp (h _), (hrowHi j).mp (h _)⟩,
      fun i => ⟨(hnormLo i).mp (h _), (hnormHi i).mp (h _)⟩, fun i => (hoff i).mp (h _)⟩
  · rintro ⟨⟨hl, hu⟩, hrow, hnorm, ho⟩ (⟨j, sign⟩ | (⟨j, sign⟩ | ⟨i, k⟩))
    · cases sign
      · exact (hlo j).mpr (hl j)
      · exact (hhi j).mpr (hu j)
    · cases sign
      · exact (hrowLo j).mpr (abs_le.mp (hrow j)).1
      · exact (hrowHi j).mpr (abs_le.mp (hrow j)).2
    · refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
      · exact (hnormLo i).mpr (hnorm i).1
      · exact (hnormHi i).mpr (hnorm i).2
      · have h : k = 0 := Subsingleton.elim _ _
        subst k
        exact (hoff i).mpr (ho i)

/-- Evaluation of a chart row gives the finite normal pairing with the stored derivative. -/
theorem aeval_targetSlabRow (Dout : Fin d → ι → Fin p.size) (j : ι) (z : W → ℝ) :
    aeval z (targetSlabRow p Dout j) =
      ∑ i, z (.inl (.inr (.inl i))) * z (.inr (Dout i j)) := by
  simp only [targetSlabRow, map_sum, map_mul, aeval_X]

/-- The distinguished normal coordinate is exactly the specified sign. -/
theorem aeval_targetSlabSign (box : TargetSlab d) (out : Fin d → Fin p.size)
    (atIndex : Fin d) (negative : Bool) (z : W → ℝ) :
    aeval z (targetSlabEquations p box out atIndex negative (.inr (.inl ()))) = 0 ↔
      z (.inl (.inr (.inl atIndex))) = targetNormalSign negative := by
  simp [targetSlabEquations, sub_eq_zero]

/-- Every nonpivot equality reads its prescribed affine interval coordinate. -/
theorem aeval_targetSlabCoord (box : TargetSlab d) (out : Fin d → Fin p.size)
    (atIndex : Fin d) (negative : Bool) (z : W → ℝ) {i : Fin d} (hi : i ≠ box.pivot) :
    aeval z (targetSlabEquations p box out atIndex negative (.inr (.inr i))) = 0 ↔
      z (.inr (out i)) = box.center i + box.halfWidth i * z (.inl (.inr (.inr i))) := by
  simp [targetSlabEquations, hi, sub_eq_zero]

end Sandwich
