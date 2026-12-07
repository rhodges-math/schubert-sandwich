import SchubertSandwich.Paper.ConditionalBox.SlabRationalDerivative
import SchubertSandwich.Paper.ConditionalBox.ChartNormals
import SchubertSandwich.RealAlgebraicSets.WeakInequalities

/-! # Reading the box and face constraints after clearing denominators -/

noncomputable section

namespace Sandwich

open MvPolynomial Set PolynomialSystems RealAlgebraicSets
open scoped BigOperators Classical

variable {d : ℕ}

/-- The box restriction on a chart coordinate, with a separate bound for a radius. -/
def slabBoxCoordinateValid (radial : Bool) (s : ℝ) : Prop :=
  if radial then s ∈ Icc 0 1 else s ∈ Icc (-1) 1

/-- The chart point carried by the three original coordinate arrays. -/
def slabBoxPoint (z : BoxSlabCoordinates d → ℝ) : Fin d → ℝ := z ∘ Sum.inl

/-- The interval coordinate array. -/
def slabBoxOffset (z : BoxSlabCoordinates d → ℝ) (i : Fin d) : ℝ := z (.inr (.inl i))

/-- The normal coordinate array. -/
def slabBoxNormal (z : BoxSlabCoordinates d → ℝ) (i : Fin d) : ℝ := z (.inr (.inr i))

/-- The box or face coordinates with the prescribed intervals and an admissible normal. -/
def slabBoxFeasible (f : (Fin d → ℝ) → Fin d → ℝ) (box : TargetSlab d)
    (radial : Fin d → Bool) (face : BoxSlabFace d) (τ : ℝ) :
    Set (BoxSlabCoordinates d → ℝ) :=
  {z | (∀ i, slabBoxCoordinateValid (radial i) (slabBoxPoint z i)) ∧
    (∀ r ∈ face, slabBoxPoint z r.1 = if r.2 then 1 else 0) ∧
    (∀ i, |slabBoxOffset z i| ≤ 1) ∧
    (∀ i, box.lower i ≤ |slabBoxNormal z i| ∧ |slabBoxNormal z i| ≤ box.upper i) ∧
    ‖slabBoxNormal z‖ = 1 ∧
    (∀ i ≠ box.pivot,
      f (slabBoxPoint z) i = box.center i + box.halfWidth i * slabBoxOffset z i) ∧
    (face = none → ∀ j, |chartNormalEntry f (slabBoxPoint z) (slabBoxNormal z) j| ≤
      Real.sqrt (d : ℝ) * τ) ∧
    ∀ r ∈ face, ∀ j ≠ r.1, chartNormalEntry f (slabBoxPoint z) (slabBoxNormal z) j = 0}

/-- The cleared normal numerator is the derivative row multiplied by the denominator squared. -/
theorem slabBoxNormalNumerator_eval (p : Fin d → MvPolynomial (Fin d) ℝ)
    (z : BoxSlabCoordinates d → ℝ) (j : Fin d) :
    aeval z (slabBoxNormalNumerator p j) =
      aeval (slabBoxPoint z) (slabBoxDenominator d) ^ 2 *
        chartNormalEntry (slabBoxRationalMap p) (slabBoxPoint z) (slabBoxNormal z) j := by
  have hq := (slabBoxDenominator_pos (z ∘ Sum.inl)).ne'
  simp only [slabBoxNormalNumerator, map_sum, map_mul, aeval_X, aeval_rename,
    chartNormalEntry, Finset.mul_sum, slabBoxRationalMap_derivative]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [slabBoxPoint, slabBoxNormal]
  field_simp [hq]

private theorem slab_interval_constraint (p : Fin d → MvPolynomial (Fin d) ℝ)
    (box : TargetSlab d) (face : BoxSlabFace d) (z : BoxSlabCoordinates d → ℝ)
    (i : Fin d) (hi : i ≠ box.pivot) :
    aeval z (slabBoxEqualities p box face (.inl ⟨i, hi⟩)) = 0 ↔
      slabBoxRationalMap p (slabBoxPoint z) i =
        box.center i + box.halfWidth i * slabBoxOffset z i := by
  simp only [slabBoxEqualities, map_sub, map_mul, map_add, aeval_C, aeval_X, aeval_rename,
    Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero, slabBoxRationalMap, slabBoxPoint,
    slabBoxOffset]
  exact (div_eq_iff (slabBoxDenominator_pos (z ∘ Sum.inl)).ne').symm

private theorem slab_normal_constraint (p : Fin d → MvPolynomial (Fin d) ℝ)
    (box : TargetSlab d) (face : BoxSlabFace d) (z : BoxSlabCoordinates d → ℝ) :
    aeval z (slabBoxEqualities p box face (.inr (.inl ()))) = 0 ↔
      ∃ i, |slabBoxNormal z i| = 1 := by
  simp only [slabBoxEqualities, map_prod, map_sub, map_one, map_pow, aeval_X,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  refine exists_congr fun i => ?_
  rw [sub_eq_zero, eq_comm]
  simpa only [one_pow, abs_one, slabBoxNormal] using
    sq_eq_sq_iff_abs_eq_abs (z (.inr (.inr i))) (1 : ℝ)

private theorem slab_face_constraint (p : Fin d → MvPolynomial (Fin d) ℝ)
    (box : TargetSlab d) (face : BoxSlabFace d) (z : BoxSlabCoordinates d → ℝ)
    (r : Fin d × Bool) (hr : r ∈ face) :
    aeval z (slabBoxEqualities p box face (.inr (.inr (.inl ⟨r, hr⟩)))) = 0 ↔
      slabBoxPoint z r.1 = if r.2 then 1 else 0 := by
  cases hs : r.2
  · simp [slabBoxEqualities, hs, slabBoxPoint]
  · simp [slabBoxEqualities, hs, slabBoxPoint, sub_eq_zero]

private theorem slab_face_normal_constraint (p : Fin d → MvPolynomial (Fin d) ℝ)
    (box : TargetSlab d) (face : BoxSlabFace d) (z : BoxSlabCoordinates d → ℝ)
    (j : Fin d) (hj : ∃ r ∈ face, j ≠ r.1) :
    aeval z (slabBoxEqualities p box face (.inr (.inr (.inr ⟨j, hj⟩)))) = 0 ↔
      chartNormalEntry (slabBoxRationalMap p) (slabBoxPoint z) (slabBoxNormal z) j = 0 := by
  simp only [slabBoxEqualities, slabBoxNormalNumerator_eval, mul_eq_zero,
    pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by decide),
    (slabBoxDenominator_pos (slabBoxPoint z)).ne', false_or]

private theorem slab_chart_constraint (p : Fin d → MvPolynomial (Fin d) ℝ)
    (box : TargetSlab d) (radial : Fin d → Bool) (face : BoxSlabFace d)
    (τ : ℝ) (z : BoxSlabCoordinates d → ℝ) (i : Fin d) :
    0 ≤ aeval z (slabBoxInequalities p box radial face τ (.inl i)) ↔
      slabBoxCoordinateValid (radial i) (slabBoxPoint z i) := by
  cases hr : radial i
  · simp only [slabBoxInequalities, slabBoxCoordinateValid, hr, Bool.false_eq_true, ite_false,
      map_sub, map_one, map_pow, aeval_X, sub_nonneg, sq_le_one_iff_abs_le_one, abs_le,
      mem_Icc, slabBoxPoint, Function.comp_apply]
  · simp only [slabBoxInequalities, slabBoxCoordinateValid, hr, ite_true, map_mul, map_sub,
      map_one, aeval_X, slabBoxPoint, Function.comp_apply, mem_Icc]
    rw [mul_nonneg_iff, sub_nonneg, sub_nonpos]
    constructor
    · rintro (h | h)
      · exact h
      · exfalso
        linarith [h.1, h.2]
    · exact Or.inl

private theorem slab_offset_constraint (p : Fin d → MvPolynomial (Fin d) ℝ)
    (box : TargetSlab d) (radial : Fin d → Bool) (face : BoxSlabFace d)
    (τ : ℝ) (z : BoxSlabCoordinates d → ℝ) (i : Fin d) :
    0 ≤ aeval z (slabBoxInequalities p box radial face τ (.inr (.inl i))) ↔
      |slabBoxOffset z i| ≤ 1 := by
  simp only [slabBoxInequalities, map_sub, map_one, map_pow, aeval_X, sub_nonneg,
    sq_le_one_iff_abs_le_one, slabBoxOffset]

private theorem slab_lower_constraint (p : Fin d → MvPolynomial (Fin d) ℝ)
    (box : TargetSlab d) (hbox : box.Valid) (radial : Fin d → Bool) (face : BoxSlabFace d)
    (τ : ℝ) (z : BoxSlabCoordinates d → ℝ) (i : Fin d) :
    0 ≤ aeval z (slabBoxInequalities p box radial face τ (.inr (.inr (.inl (i, false))))) ↔
      box.lower i ≤ |slabBoxNormal z i| := by
  simp only [slabBoxInequalities, Bool.false_eq_true, ite_false, map_sub, map_pow, aeval_X,
    aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_nonneg]
  rw [← sq_abs (z (.inr (.inr i)))]
  exact sq_le_sq₀ (hbox.1 i).2.1 (abs_nonneg _)

private theorem slab_upper_constraint (p : Fin d → MvPolynomial (Fin d) ℝ)
    (box : TargetSlab d) (hbox : box.Valid) (radial : Fin d → Bool) (face : BoxSlabFace d)
    (τ : ℝ) (z : BoxSlabCoordinates d → ℝ) (i : Fin d) :
    0 ≤ aeval z (slabBoxInequalities p box radial face τ (.inr (.inr (.inl (i, true))))) ↔
      |slabBoxNormal z i| ≤ box.upper i := by
  simp only [slabBoxInequalities, ite_true, map_sub, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, sub_nonneg]
  rw [← sq_abs (z (.inr (.inr i)))]
  exact sq_le_sq₀ (abs_nonneg _) ((hbox.1 i).2.1.trans (hbox.1 i).2.2.1)

private theorem slab_full_normal_constraint (p : Fin d → MvPolynomial (Fin d) ℝ)
    (box : TargetSlab d) (radial : Fin d → Bool) (face : BoxSlabFace d)
    {τ : ℝ} (hτ : 0 ≤ τ) (z : BoxSlabCoordinates d → ℝ) (j : Fin d) (hj : face = none) :
    0 ≤ aeval z (slabBoxInequalities p box radial face τ (.inr (.inr (.inr ⟨j, hj⟩)))) ↔
      |chartNormalEntry (slabBoxRationalMap p) (slabBoxPoint z) (slabBoxNormal z) j| ≤
        Real.sqrt (d : ℝ) * τ := by
  let Q := aeval (slabBoxPoint z) (slabBoxDenominator d)
  let W := chartNormalEntry (slabBoxRationalMap p) (slabBoxPoint z) (slabBoxNormal z) j
  have hQ : 0 < Q := slabBoxDenominator_pos _
  simp only [slabBoxInequalities, map_sub, map_mul, map_pow, aeval_C, aeval_rename,
    Algebra.algebraMap_self, RingHom.id_apply, slabBoxNormalNumerator_eval]
  change 0 ≤ (d : ℝ) * τ ^ 2 * Q ^ 4 - (Q ^ 2 * W) ^ 2 ↔ _
  rw [show (d : ℝ) * τ ^ 2 * Q ^ 4 - (Q ^ 2 * W) ^ 2 =
    Q ^ 4 * ((Real.sqrt (d : ℝ) * τ) ^ 2 - W ^ 2) by
    rw [mul_pow (Real.sqrt (d : ℝ)), Real.sq_sqrt (by positivity)]
    ring]
  rw [mul_nonneg_iff_of_pos_left (pow_pos hQ _), sub_nonneg, ← sq_abs W]
  exact sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hτ)

/-- The cleared equality and inequality system has exactly the prescribed admissible points. -/
theorem weakZeroSet_slabBox (p : Fin d → MvPolynomial (Fin d) ℝ)
    (box : TargetSlab d) (hbox : box.Valid) (radial : Fin d → Bool) (face : BoxSlabFace d)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    weakZeroSet (slabBoxEqualities p box face) (slabBoxInequalities p box radial face τ) =
      slabBoxFeasible (slabBoxRationalMap p) box radial face τ := by
  ext z
  constructor
  · rintro ⟨hh, hg⟩
    have hbin (i : Fin d) : box.lower i ≤ |slabBoxNormal z i| ∧
        |slabBoxNormal z i| ≤ box.upper i :=
      ⟨(slab_lower_constraint p box hbox radial face τ z i).mp
        (hg (.inr (.inr (.inl (i, false))))),
        (slab_upper_constraint p box hbox radial face τ z i).mp
          (hg (.inr (.inr (.inl (i, true)))))⟩
    have hnorm : ‖slabBoxNormal z‖ = 1 := (targetNormal_norm_eq_one_iff _).mpr
      ⟨fun i => (hbin i).2.trans (hbox.1 i).2.2.2,
        (slab_normal_constraint p box face z).mp (hh (.inr (.inl ())))⟩
    exact ⟨fun i => (slab_chart_constraint p box radial face τ z i).mp (hg (.inl i)),
      fun r hr => (slab_face_constraint p box face z r hr).mp (hh (.inr (.inr (.inl ⟨r, hr⟩)))),
      fun i => (slab_offset_constraint p box radial face τ z i).mp (hg (.inr (.inl i))),
      hbin, hnorm,
      fun i hi => (slab_interval_constraint p box face z i hi).mp (hh (.inl ⟨i, hi⟩)),
      fun hf j => (slab_full_normal_constraint p box radial face hτ z j hf).mp
        (hg (.inr (.inr (.inr ⟨j, hf⟩)))),
      fun r hr j hj => (slab_face_normal_constraint p box face z j ⟨r, hr, hj⟩).mp
        (hh (.inr (.inr (.inr ⟨j, r, hr, hj⟩))))⟩
  · rintro ⟨hx, hface, hu, hbin, hnorm, hinterval, hfull, hkernel⟩
    constructor
    · intro k
      rcases k with ⟨i, hi⟩ | (_ | (⟨r, hr⟩ | ⟨j, hj⟩))
      · exact (slab_interval_constraint p box face z i hi).mpr (hinterval i hi)
      · exact (slab_normal_constraint p box face z).mpr
          ((targetNormal_norm_eq_one_iff _).mp hnorm).2
      · exact (slab_face_constraint p box face z r hr).mpr (hface r hr)
      · obtain ⟨r, hr, hne⟩ := hj
        exact (slab_face_normal_constraint p box face z j ⟨r, hr, hne⟩).mpr (hkernel r hr j hne)
    · intro k
      rcases k with i | (i | (⟨i, sign⟩ | ⟨j, hj⟩))
      · exact (slab_chart_constraint p box radial face τ z i).mpr (hx i)
      · exact (slab_offset_constraint p box radial face τ z i).mpr (hu i)
      · cases sign
        · exact (slab_lower_constraint p box hbox radial face τ z i).mpr (hbin i).1
        · exact (slab_upper_constraint p box hbox radial face τ z i).mpr (hbin i).2
      · exact (slab_full_normal_constraint p box radial face hτ z j hj).mpr (hfull hj j)

/-- Every feasible tuple lies in the unit coordinate box. -/
theorem slabBoxFeasible_inBox {f : (Fin d → ℝ) → Fin d → ℝ} {box : TargetSlab d}
    {radial : Fin d → Bool} {face : BoxSlabFace d} {τ : ℝ}
    {z : BoxSlabCoordinates d → ℝ} (hz : z ∈ slabBoxFeasible f box radial face τ)
    (i : BoxSlabCoordinates d) :
    |z i| ≤ 1 := by
  obtain ⟨hx, _, hu, _, hnorm, _, _, _⟩ := hz
  rcases i with i | (i | i)
  · have h := hx i
    cases hr : radial i
    · exact abs_le.mpr (by simpa only [slabBoxCoordinateValid, hr, Bool.false_eq_true,
        ite_false, mem_Icc, slabBoxPoint, Function.comp_apply] using h)
    · have hs : 0 ≤ z (.inl i) ∧ z (.inl i) ≤ 1 := by
        simpa only [slabBoxCoordinateValid, hr, ite_true, mem_Icc, slabBoxPoint,
          Function.comp_apply] using h
      exact abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hs.1, hs.2⟩
  · exact hu i
  · exact ((targetNormal_norm_eq_one_iff _).mp hnorm).1 i

end Sandwich
