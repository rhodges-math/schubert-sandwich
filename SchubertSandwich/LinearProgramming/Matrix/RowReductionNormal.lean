import SchubertSandwich.LinearProgramming.Matrix.RowReduction
import SchubertSandwich.LinearProgramming.Matrix.Inverse

/-!
# Deterministic normalized rows

Singular matrices use the first-free relation from their transposed row-reduction problem.
Nonsingular matrices use the first inverse row of maximal one-norm. Integer numerator formulas
provide the corresponding exact-arithmetic representation at a common positive denominator.
-/

open Matrix
open scoped BigOperators

namespace LinearProgramming

/-- The least index attaining the maximum of a finite family, or none for an empty family. -/
def firstMaxIndex {α : Type*} [LinearOrder α] {d : ℕ} (f : Fin d → α) : Option (Fin d) :=
  let s := Finset.univ.filter fun i => ∀ j, f j ≤ f i
  if h : s.Nonempty then some (s.min' h) else none

/-- A nonempty finite family has an index selected by the deterministic maximum rule. -/
theorem exists_firstMaxIndex {α : Type*} [LinearOrder α] {d : ℕ}
    (f : Fin d → α) (hd : 0 < d) : ∃ i, firstMaxIndex f = some i := by
  let s := Finset.univ.filter fun i => ∀ j, f j ≤ f i
  have hu : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ f hu
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun j => hi j (Finset.mem_univ _)⟩⟩
  exact ⟨s.min' hs, by simp only [firstMaxIndex, s, dite_eq_left hs]⟩

/-- A selected maximum dominates the entire finite family. -/
theorem firstMaxIndex_max {α : Type*} [LinearOrder α] {d : ℕ}
    {f : Fin d → α} {i : Fin d} (hi : firstMaxIndex f = some i) (j : Fin d) :
    f j ≤ f i := by
  dsimp only [firstMaxIndex] at hi
  split_ifs at hi with h
  · have heq := Option.some.inj hi
    have hmem := Finset.mem_filter.mp (Finset.min'_mem _ h)
    simpa only [heq] using hmem.2 j

/-- Among all maximizing indices, the selected one is first. -/
theorem firstMaxIndex_le {α : Type*} [LinearOrder α] {d : ℕ}
    {f : Fin d → α} {i : Fin d} (hi : firstMaxIndex f = some i)
    (j : Fin d) (hj : ∀ k, f k ≤ f j) : i ≤ j := by
  dsimp only [firstMaxIndex] at hi
  split_ifs at hi with h
  · have heq := Option.some.inj hi
    rw [← heq]
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-- The first maximizing index depends only on the pairwise ordering of the values. -/
theorem firstMaxIndex_eq_of_order_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {d : ℕ} (f : Fin d → α) (g : Fin d → β)
    (h : ∀ i j, f i ≤ f j ↔ g i ≤ g j) : firstMaxIndex f = firstMaxIndex g := by
  have hs : (Finset.univ.filter fun i => ∀ j, f j ≤ f i) =
      (Finset.univ.filter fun i => ∀ j, g j ≤ g i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall_congr' fun j => h j i
  dsimp only [firstMaxIndex]
  rw [hs]

/-- A positive common factor preserves the first maximizing index. -/
theorem firstMaxIndex_mul_pos {d : ℕ} (f : Fin d → ℚ) {c : ℚ} (hc : 0 < c) :
    firstMaxIndex (fun i => c * f i) = firstMaxIndex f := by
  apply firstMaxIndex_eq_of_order_iff
  intro i j
  simpa only [mul_comm] using
    (mul_le_mul_iff_left₀ hc : f i * c ≤ f j * c ↔ f i ≤ f j)

/-- The largest absolute entry of a finite rational vector, zero in dimension zero. -/
def rowMaxAbs {d : ℕ} (v : Fin d → ℚ) : ℚ :=
  (firstMaxIndex (fun i => |v i|)).elim 0 (fun i => |v i|)

/-- A selected absolute maximum is exactly the row scale. -/
theorem rowMaxAbs_eq_of_firstMaxIndex {d : ℕ} {v : Fin d → ℚ} {i : Fin d}
    (hi : firstMaxIndex (fun j => |v j|) = some i) : rowMaxAbs v = |v i| := by
  simp only [rowMaxAbs, hi, Option.elim_some]

/-- The absolute row scale is nonnegative, including for empty rows. -/
theorem rowMaxAbs_nonneg {d : ℕ} (v : Fin d → ℚ) : 0 ≤ rowMaxAbs v := by
  cases hi : firstMaxIndex (fun i => |v i|) with
  | none => simp only [rowMaxAbs, hi, Option.elim_none, le_refl]
  | some i => rw [rowMaxAbs_eq_of_firstMaxIndex hi]; exact abs_nonneg _

/-- Every absolute coordinate is at most the selected row scale. -/
theorem abs_le_rowMaxAbs {d : ℕ} (v : Fin d → ℚ) (i : Fin d) : |v i| ≤ rowMaxAbs v := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  obtain ⟨j, hj⟩ := exists_firstMaxIndex (fun i => |v i|) hd
  rw [rowMaxAbs_eq_of_firstMaxIndex hj]
  exact firstMaxIndex_max hj i

/-- The row scale vanishes exactly for the zero vector. -/
theorem rowMaxAbs_eq_zero_iff {d : ℕ} (v : Fin d → ℚ) : rowMaxAbs v = 0 ↔ v = 0 := by
  constructor
  · intro hzero
    ext i
    exact abs_eq_zero.mp (le_antisymm ((abs_le_rowMaxAbs v i).trans hzero.le) (abs_nonneg _))
  · rintro rfl
    cases hi : firstMaxIndex (fun i : Fin d => |(0 : Fin d → ℚ) i|) with
    | none => simp only [rowMaxAbs, hi, Option.elim_none]
    | some i => simp only [rowMaxAbs_eq_of_firstMaxIndex hi, Pi.zero_apply, abs_zero]

/-- A nonzero row has positive normalization scale. -/
theorem rowMaxAbs_pos {d : ℕ} {v : Fin d → ℚ} (hv : v ≠ 0) : 0 < rowMaxAbs v := by
  exact lt_of_le_of_ne (rowMaxAbs_nonneg v) (Ne.symm ((rowMaxAbs_eq_zero_iff v).not.mpr hv))

/-- Positive uniform scaling commutes with the absolute row maximum. -/
theorem rowMaxAbs_mul_pos {d : ℕ} (v : Fin d → ℚ) {c : ℚ} (hc : 0 < c) :
    rowMaxAbs (fun i => c * v i) = c * rowMaxAbs v := by
  have hindex := firstMaxIndex_mul_pos (fun i => |v i|) hc
  cases hi : firstMaxIndex (fun i => |v i|) with
  | none =>
    simp only [rowMaxAbs, abs_mul, abs_of_pos hc, hindex, hi, Option.elim_none, mul_zero]
  | some i =>
    simp only [rowMaxAbs, abs_mul, abs_of_pos hc, hindex, hi, Option.elim_some]

/-- Dividing a nonzero row by its scale bounds every absolute coordinate by one. -/
theorem abs_div_rowMaxAbs_le_one {d : ℕ} {v : Fin d → ℚ} (hv : v ≠ 0) (i : Fin d) :
    |v i / rowMaxAbs v| ≤ 1 := by
  rw [abs_div, abs_of_pos (rowMaxAbs_pos hv)]
  exact (div_le_one₀ (rowMaxAbs_pos hv)).2 (abs_le_rowMaxAbs v i)

/-- A normalized nonzero row has an absolute coordinate exactly one. -/
theorem exists_abs_div_rowMaxAbs_eq_one {d : ℕ} {v : Fin d → ℚ} (hv : v ≠ 0) :
    ∃ i, |v i / rowMaxAbs v| = 1 := by
  have hd : 0 < d := by
    by_contra hd
    have hzero : d = 0 := by omega
    subst d
    exact hv (funext fun i => Fin.elim0 i)
  obtain ⟨i, hi⟩ := exists_firstMaxIndex (fun i => |v i|) hd
  refine ⟨i, ?_⟩
  rw [abs_div, abs_of_pos (rowMaxAbs_pos hv), ← rowMaxAbs_eq_of_firstMaxIndex hi]
  exact div_self (rowMaxAbs_pos hv).ne'

/-- Extend a finite matrix by zero outside its active square. -/
def matrixEntry {R : Type*} [Zero R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) (i j : ℕ) : R :=
  if hi : i < d then if hj : j < d then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

/-- Reading an active finite matrix entry through its natural extension changes nothing. -/
@[simp] theorem matrixEntry_fin {R : Type*} [Zero R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) (i j : Fin d) : matrixEntry A i j = A i j := by
  simp only [matrixEntry, dite_eq_left i.isLt, dite_eq_left j.isLt]

/-- Reassembling the active square of a zero-extended finite matrix recovers that matrix. -/
theorem of_matrixEntry {R : Type*} [Zero R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) : (Matrix.of fun i j : Fin d => matrixEntry A i j) = A := by
  ext i j
  exact matrixEntry_fin A i j

/-- The unnormalized deterministic row: first-free relation or first maximal inverse row. -/
noncomputable def slabVector {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) : Fin d → ℚ :=
  if A.det = 0 then firstFreeVector (matrixEntry A) d else
    (firstMaxIndex (fun i => ∑ j, |A⁻¹ i j|)).elim 0 (fun i => A⁻¹ i)

/-- The selected unnormalized row is nonzero in positive dimension. -/
theorem slabVector_ne_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hd : 0 < d) :
    slabVector A ≠ 0 := by
  unfold slabVector
  split_ifs with hdet
  · have hdet' : (Matrix.of fun i j : Fin d => matrixEntry A i j).det = 0 := by
      have hmatrix : (Matrix.of fun i j : Fin d => matrixEntry A i j) = A := by
        ext i j
        exact matrixEntry_fin A i j
      rw [hmatrix]
      exact hdet
    have hfree := firstDependentRow_lt_of_det_eq_zero hd hdet'
    intro hzero
    have hi := congrFun hzero ⟨firstDependentRow (matrixEntry A) d, hfree⟩
    rw [firstFreeVector_first hfree] at hi
    exact one_ne_zero hi
  · obtain ⟨i, hi⟩ := exists_firstMaxIndex (fun i => ∑ j, |A⁻¹ i j|) hd
    rw [hi, Option.elim_some]
    intro hzero
    have hrow : ∀ j, A⁻¹ i j = 0 := fun j => congrFun hzero j
    have hproduct := congrArg (fun M : Matrix (Fin d) (Fin d) ℚ => M i i)
      (Matrix.nonsing_inv_mul (A := A) (isUnit_iff_ne_zero.mpr hdet))
    simp [Matrix.mul_apply, hrow] at hproduct

/-- The deterministic row normalized by its largest absolute coordinate. -/
noncomputable def slabNormal {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) : Fin d → ℚ :=
  fun i => slabVector A i / rowMaxAbs (slabVector A)

/-- Every absolute coordinate of the deterministic normalized row is at most one. -/
theorem abs_slabNormal_le_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hd : 0 < d)
    (i : Fin d) : |slabNormal A i| ≤ 1 :=
  abs_div_rowMaxAbs_le_one (slabVector_ne_zero A hd) i

/-- The deterministic normalized row has an absolute coordinate exactly one. -/
theorem exists_abs_slabNormal_eq_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hd : 0 < d) :
    ∃ i, |slabNormal A i| = 1 :=
  exists_abs_div_rowMaxAbs_eq_one (slabVector_ne_zero A hd)

/-- Exact integer numerators implementing the normalized row at a common denominator. -/
def slabNormalNumerator (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) (i : ℕ) : ℤ :=
  if i < d then
    if (Matrix.of fun a b : Fin d => B a b).det = 0 then
      rowRelationNumerator B d (firstDependentRow B d) i
    else
      (firstMaxIndex (fun a : Fin d => inverseRowSum B d D a)).elim 0
        (fun a => inverseNum B d D a i)
  else 0

/-- The integer normalization denominator is the largest absolute numerator coordinate. -/
def slabNormalScale (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) : ℤ :=
  ((Finset.univ : Finset (Fin d)).sup (fun i => (slabNormalNumerator B d D i).natAbs) : ℕ)

/-- The integer normalization denominator is nonnegative, including in dimension zero. -/
theorem slabNormalScale_nonneg (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) :
    0 ≤ slabNormalScale B d D := Int.natCast_nonneg _

/-- Every absolute integer numerator is bounded by the selected integer scale. -/
theorem abs_slabNormalNumerator_le_scale (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) (i : Fin d) :
    |slabNormalNumerator B d D i| ≤ slabNormalScale B d D := by
  have h := Finset.le_sup (f := fun j : Fin d => (slabNormalNumerator B d D j).natAbs)
    (Finset.mem_univ i)
  change |slabNormalNumerator B d D i| ≤
    (((Finset.univ : Finset (Fin d)).sup
      (fun j => (slabNormalNumerator B d D j).natAbs) : ℕ) : ℤ)
  rw [← Int.natCast_natAbs]
  exact_mod_cast h


end LinearProgramming
