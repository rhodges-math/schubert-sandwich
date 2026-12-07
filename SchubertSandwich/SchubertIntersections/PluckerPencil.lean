import SchubertSandwich.SchubertIntersections.PluckerDivisors

/-! # A common pencil of two translated Plücker sections

Both sections are evaluated on the same frame of the flag. Right upper change
of that frame multiplies both sections by the same initial diagonal product,
so every pencil member has a frame-independent vanishing condition.
-/

namespace SchubertIntersections

open FlagVarieties Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The linear pencil of two selected minors after their prescribed left translations. -/
def pluckerPencil (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B : Matrix (Fin n) (Fin n) R) (t : R) (M : Matrix (Fin n) (Fin n) R) : R :=
  pluckerCoordinate a (pluckerCutColumns cut) (A * M) +
    t * pluckerCoordinate b (pluckerCutColumns cut) (B * M)

/-- Both translated sections have the same upper-frame character. -/
theorem pluckerPencil_mul_upper (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B M U : Matrix (Fin n) (Fin n) R) (hU : U.IsUpperTriangular) (t : R) :
    pluckerPencil a b cut A B t (M * U) = pluckerPencil a b cut A B t M *
      ∏ i : Fin (cut.val + 1), U (pluckerCutColumns cut i) (pluckerCutColumns cut i) := by
  simp only [pluckerPencil, ← Matrix.mul_assoc,
    pluckerCoordinate_mul_upper a cut (A * M) U hU,
    pluckerCoordinate_mul_upper b cut (B * M) U hU]
  ring

/-- Upper unit changes preserve the zero condition of every pencil member. -/
theorem pluckerPencil_mul_upperUnit_eq_zero_iff {K : Type*} [Field K]
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B M : Matrix (Fin n) (Fin n) K) (u : UpperUnits n K) (t : K) :
    pluckerPencil a b cut A B t (M * u.val.val) = 0 ↔
      pluckerPencil a b cut A B t M = 0 := by
  rw [pluckerPencil_mul_upper a b cut A B M u.val.val u.prop t]
  have hu : (∏ i : Fin (cut.val + 1),
      u.val.val (pluckerCutColumns cut i) (pluckerCutColumns cut i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => upperUnits_diag_ne_zero u _)
  simp only [mul_eq_zero, hu, or_false]

/-- Any two invertible frames of a flag test the same pencil member's vanishing. -/
theorem pluckerPencil_zero_iff_of_flag_eq {K : Type*} [Field K]
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B M N : Matrix (Fin n) (Fin n) K) (t : K)
    (hM : IsUnit M.det) (hN : IsUnit N.det) (hFlag : matrixFlag M hM = matrixFlag N hN) :
    pluckerPencil a b cut A B t M = 0 ↔ pluckerPencil a b cut A B t N = 0 := by
  obtain ⟨u, hu⟩ := exists_upperUnits_mul_of_matrixFlag_eq M N hM hN hFlag
  have hz := pluckerPencil_mul_upperUnit_eq_zero_iff a b cut A B M u t
  rw [hu] at hz
  exact hz.symm

/-- The pencil is compatible with evaluation in every coefficient ring. -/
theorem map_pluckerPencil {S : Type*} [CommRing S] (f : R →+* S)
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B M : Matrix (Fin n) (Fin n) R) (t : R) :
    f (pluckerPencil a b cut A B t M) =
      pluckerPencil a b cut (A.map f) (B.map f) (f t) (M.map f) := by
  simp only [pluckerPencil, map_add, map_mul, map_pluckerCoordinate, Matrix.map_mul]

/-- The zero pencil parameter is the first translated Plücker section. -/
@[simp] theorem pluckerPencil_zero (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B M : Matrix (Fin n) (Fin n) R) :
    pluckerPencil a b cut A B (0 : R) M = pluckerCoordinate a (pluckerCutColumns cut) (A * M) := by
  simp only [pluckerPencil, zero_mul, add_zero]

/-- Exchanging the two sections and inverting a unit parameter gives the same zero condition. -/
theorem pluckerPencil_reverse_zero_iff {K : Type*} [Field K]
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B M : Matrix (Fin n) (Fin n) K) {t : K} (ht : t ≠ 0) :
    pluckerPencil a b cut A B t M = 0 ↔ pluckerPencil b a cut B A t⁻¹ M = 0 := by
  have hmul : pluckerPencil a b cut A B t M =
      t * pluckerPencil b a cut B A t⁻¹ M := by
    unfold pluckerPencil
    field_simp
    ring
  rw [hmul, mul_eq_zero]
  simp only [ht, false_or]

end SchubertIntersections
