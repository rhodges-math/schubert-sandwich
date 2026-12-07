import SchubertSandwich.SchubertIntersections.CellFrames
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Matrix.Normed

/-!
# Affine coordinates for invertible upper triangular matrices

The entries on and above the diagonal form a complex vector space. Requiring
its matrix determinant to be nonzero is an open condition, and this open set
is exactly the upper triangular subgroup used by incidence coordinates.
-/

noncomputable section

namespace SchubertIntersections

open scoped Matrix.Norms.Frobenius

universe u

/-- Entries on and above the diagonal of an `n` by `n` matrix. -/
abbrev UpperIndex (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

/-- Insert the upper entries and fill the strict lower triangle with zeroes. -/
def upperMatrixLinear (R : Type u) [CommRing R] (n : ℕ) :
    (UpperIndex n → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun a i j := if h : i ≤ j then a ⟨(i, j), h⟩ else 0
  map_add' a b := by
    ext i j
    change (if h : i ≤ j then (a + b) ⟨(i, j), h⟩ else 0) =
      (if h : i ≤ j then a ⟨(i, j), h⟩ else 0) +
        (if h : i ≤ j then b ⟨(i, j), h⟩ else 0)
    split_ifs <;> simp
  map_smul' r a := by
    ext i j
    change (if h : i ≤ j then (r • a) ⟨(i, j), h⟩ else 0) =
      r • (if h : i ≤ j then a ⟨(i, j), h⟩ else 0)
    split_ifs <;> simp

/-- The inserted matrix is upper triangular. -/
theorem upperMatrixLinear_isUpperTriangular {R : Type u} [CommRing R] {n : ℕ}
    (a : UpperIndex n → R) : (upperMatrixLinear R n a).IsUpperTriangular := by
  intro i j hji
  change (if h : i ≤ j then a ⟨(i, j), h⟩ else 0) = 0
  exact dite_eq_right (not_le_of_gt hji)

/-- Reading an upper entry after insertion returns its coordinate. -/
@[simp] theorem upperMatrixLinear_apply_upper {R : Type u} [CommRing R] {n : ℕ}
    (a : UpperIndex n → R) (p : UpperIndex n) :
    upperMatrixLinear R n a p.val.1 p.val.2 = a p := by
  change (if h : p.val.1 ≤ p.val.2 then a ⟨p.val, h⟩ else 0) = a p
  exact dite_eq_left p.prop

/-- Reading all upper entries determines an upper triangular matrix. -/
theorem upperMatrixLinear_coordinates {R : Type u} [CommRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : M.IsUpperTriangular) :
    upperMatrixLinear R n (fun p => M p.val.1 p.val.2) = M := by
  ext i j
  change (if _h : i ≤ j then M i j else 0) = M i j
  by_cases hij : i ≤ j
  · exact dite_eq_left hij
  · exact (dite_eq_right hij).trans (hM (lt_of_not_ge hij)).symm

/-- Insertion of upper entries commutes with coefficient ring homomorphisms. -/
theorem map_upperMatrixLinear {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (a : UpperIndex n → R) (f : R →+* S) :
    (upperMatrixLinear R n a).map f = upperMatrixLinear S n (fun p => f (a p)) := by
  ext i j
  change f (if h : i ≤ j then a ⟨(i, j), h⟩ else 0) =
    (if h : i ≤ j then f (a ⟨(i, j), h⟩) else 0)
  by_cases hij : i ≤ j
  · simp only [hij, dite_true]
  · simp only [hij, dite_false, map_zero]

/-- Upper-entry insertion is complex analytic on the entire coordinate space. -/
theorem analyticOnNhd_upperMatrixLinear (n : ℕ) :
    AnalyticOnNhd ℂ (upperMatrixLinear ℂ n) Set.univ :=
  ((upperMatrixLinear ℂ n).toContinuousLinearMap).analyticOnNhd Set.univ

/-- The affine open on which the inserted upper triangular matrix is invertible. -/
def upperCoordinateDomain (n : ℕ) : Set (UpperIndex n → ℂ) :=
  {a | (upperMatrixLinear ℂ n a).det ≠ 0}

/-- Invertibility cuts out an open subset of the upper-entry coordinate space. -/
theorem isOpen_upperCoordinateDomain (n : ℕ) : IsOpen (upperCoordinateDomain n) := by
  exact isOpen_ne_fun
    ((upperMatrixLinear ℂ n).continuous_of_finiteDimensional.matrix_det) continuous_const

/-- Invertible upper-entry coordinates identify exactly with upper triangular units. -/
def upperCoordinatesEquiv (n : ℕ) : upperCoordinateDomain n ≃ UpperUnits n ℂ where
  toFun a := ⟨Matrix.GeneralLinearGroup.mk''
    (upperMatrixLinear ℂ n a.val) (isUnit_iff_ne_zero.mpr a.prop),
      upperMatrixLinear_isUpperTriangular a.val⟩
  invFun b := ⟨fun p => (b.val : Matrix (Fin n) (Fin n) ℂ) p.val.1 p.val.2, by
    change (upperMatrixLinear ℂ n
      (fun p => (b.val : Matrix (Fin n) (Fin n) ℂ) p.val.1 p.val.2)).det ≠ 0
    rw [upperMatrixLinear_coordinates b.prop]
    exact Matrix.GeneralLinearGroup.det_ne_zero b.val⟩
  left_inv a := by
    apply Subtype.ext
    funext p
    exact upperMatrixLinear_apply_upper a.val p
  right_inv b := by
    apply Subtype.ext
    apply Units.ext
    exact upperMatrixLinear_coordinates b.prop

/-- Upper-entry coordinates identify the affine open and the Borel subgroup topologically. -/
def upperCoordinatesHomeomorph (n : ℕ) : upperCoordinateDomain n ≃ₜ UpperUnits n ℂ where
  toEquiv := upperCoordinatesEquiv n
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_matrixUnits_of_continuous _
      ((upperMatrixLinear ℂ n).continuous_of_finiteDimensional.comp continuous_subtype_val)
      (fun a => isUnit_iff_ne_zero.mpr a.prop)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro p
    exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem p.val.1 p.val.2

end SchubertIntersections
