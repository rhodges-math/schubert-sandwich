import SchubertSandwich.SchubertIntersections.PluckerPencil
import SchubertSandwich.SchubertIntersections.FieldFlagTopology
import SchubertSandwich.SchubertIntersections.CellFrames

/-! # Closed flag loci of the translated Plücker pencil

Frame independence descends each equation from invertible matrices to flags.
The unitary frame projection is an open quotient map, so the joint equation is
closed in the product of the compact flag space and the parameter line.
-/

namespace SchubertIntersections

open FlagVarieties Matrix

/-- Flags on a specified member of the translated Plücker pencil. -/
def pluckerPencilSet {K : Type*} [Field K] {n : ℕ}
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B : Matrix (Fin n) (Fin n) K) (t : K) : Set (CoordinateFlag K n) :=
  {P | ∃ (M : Matrix (Fin n) (Fin n) K) (hM : IsUnit M.det),
    matrixFlag M hM = P ∧ pluckerPencil a b cut A B t M = 0}

/-- A pencil member is tested by its equation in any chosen invertible frame. -/
theorem matrixFlag_mem_pluckerPencilSet_iff {K : Type*} [Field K] {n : ℕ}
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B M : Matrix (Fin n) (Fin n) K) (t : K) (hM : IsUnit M.det) :
    matrixFlag M hM ∈ pluckerPencilSet a b cut A B t ↔ pluckerPencil a b cut A B t M = 0 := by
  constructor
  · rintro ⟨N, hN, hFlag, hz⟩
    exact (pluckerPencil_zero_iff_of_flag_eq a b cut A B N M t hN hM hFlag).mp hz
  · intro hz
    exact ⟨M, hM, rfl, hz⟩

/-- The zero member is the first selected divisor after the prescribed flag transport. -/
theorem pluckerPencilSet_zero_transport {K : Type*} [Field K] {n : ℕ}
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (g : Matrix.GeneralLinearGroup (Fin n) K) (B : Matrix (Fin n) (Fin n) K)
    (P : CoordinateFlag K n) :
    P ∈ pluckerPencilSet a b cut g.val B 0 ↔
      P.transport (g.val.toLinearEquiv' g.isUnit.invertible) ∈ pluckerDivisor a cut := by
  obtain ⟨M, hM, rfl⟩ := exists_matrixFlag_eq P
  let m := Matrix.GeneralLinearGroup.mk'' M hM
  have hg : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit
  have hGM : IsUnit (g.val * M).det := by
    rw [Matrix.det_mul]
    exact hg.mul hM
  have htransport := matrixFlag_units_transport g m
  change (matrixFlag M hM).transport (g.val.toLinearEquiv' g.isUnit.invertible) =
    matrixFlag (g.val * M) hGM at htransport
  rw [matrixFlag_mem_pluckerPencilSet_iff, pluckerPencil_zero,
    htransport, matrixFlag_mem_pluckerDivisor_iff]

/-- The joint pencil equation is a continuous function of a unitary frame and its parameter. -/
theorem continuous_pluckerPencil_unitary {n : ℕ}
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (fun z : Matrix.unitaryGroup (Fin n) ℂ × ℂ =>
      pluckerPencil a b cut A B z.2 (z.1 : Matrix (Fin n) (Fin n) ℂ)) := by
  have hM : Continuous (fun z : Matrix.unitaryGroup (Fin n) ℂ × ℂ =>
      (z.1 : Matrix (Fin n) (Fin n) ℂ)) := continuous_subtype_val.comp continuous_fst
  have hAM : Continuous (fun z : Matrix.unitaryGroup (Fin n) ℂ × ℂ =>
      A * (z.1 : Matrix (Fin n) (Fin n) ℂ)) := continuous_const.matrix_mul hM
  have hBM : Continuous (fun z : Matrix.unitaryGroup (Fin n) ℂ × ℂ =>
      B * (z.1 : Matrix (Fin n) (Fin n) ℂ)) := continuous_const.matrix_mul hM
  have hA := (hAM.matrix_submatrix
    (fun i => a (pluckerCutColumns cut i)) (pluckerCutColumns cut)).matrix_det
  have hB := (hBM.matrix_submatrix
    (fun i => b (pluckerCutColumns cut i)) (pluckerCutColumns cut)).matrix_det
  exact hA.add (continuous_snd.mul hB)

attribute [local irreducible] matrixFlag pluckerPencilSet

/-- The joint zero locus of the pencil is closed over the full complex parameter line. -/
theorem isClosed_pluckerPencilLocus {n : ℕ}
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    IsClosed {z : CoordinateFlag ℂ n × ℂ | z.1 ∈ pluckerPencilSet a b cut A B z.2} := by
  let f : Matrix.unitaryGroup (Fin n) ℂ → CoordinateFlag ℂ n := fun U =>
    matrixFlag (U : Matrix (Fin n) (Fin n) ℂ) (Matrix.UnitaryGroup.det_isUnit U)
  have hq : IsOpenQuotientMap (Prod.map f (id : ℂ → ℂ)) :=
    (isOpenQuotientMap_matrixFlag_unitary n).prodMap IsOpenQuotientMap.id
  apply hq.isQuotientMap.isCoinducing.isClosed_preimage.mp
  have heq : (Prod.map f (id : ℂ → ℂ)) ⁻¹'
      {z : CoordinateFlag ℂ n × ℂ | z.1 ∈ pluckerPencilSet a b cut A B z.2} =
      {z : Matrix.unitaryGroup (Fin n) ℂ × ℂ |
        pluckerPencil a b cut A B z.2 (z.1 : Matrix (Fin n) (Fin n) ℂ) = 0} := by
    ext z
    exact matrixFlag_mem_pluckerPencilSet_iff a b cut A B _ z.2
      (Matrix.UnitaryGroup.det_isUnit z.1)
  rw [heq]
  exact isClosed_eq (continuous_pluckerPencil_unitary a b cut A B) continuous_const

/-- Each pencil member is closed in the compact analytic flag space. -/
theorem isClosed_pluckerPencilSet {n : ℕ}
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    IsClosed (pluckerPencilSet a b cut A B t) :=
  (isClosed_pluckerPencilLocus a b cut A B).preimage (continuous_id.prodMk continuous_const)

/-- A nonzero parameter and the reciprocal parameter of the reversed pencil
define the same flags. -/
theorem pluckerPencilSet_reverse {K : Type*} [Field K] {n : ℕ}
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B : Matrix (Fin n) (Fin n) K) {t : K} (ht : t ≠ 0) :
    pluckerPencilSet a b cut A B t = pluckerPencilSet b a cut B A t⁻¹ := by
  ext P
  obtain ⟨M, hM, rfl⟩ := exists_matrixFlag_eq P
  rw [matrixFlag_mem_pluckerPencilSet_iff, matrixFlag_mem_pluckerPencilSet_iff,
    pluckerPencil_reverse_zero_iff a b cut A B M ht]

end SchubertIntersections
