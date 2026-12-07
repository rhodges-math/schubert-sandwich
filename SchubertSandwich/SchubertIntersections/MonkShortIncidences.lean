import SchubertSandwich.SchubertIntersections.PrincipalGoodParameters
import SchubertSandwich.SchubertIntersections.BoundaryNullity

/-! # Avoiding all lower-dimensional Schubert intersections

The cell/Borel parametrization puts every short Schubert intersection over the
proved null union of short polynomial images. A nonempty principal open of matrix
parameters therefore contains a pair avoiding every such intersection at once.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert.FinPermutation MeasureTheory

/-- Any intersection with insufficient total cell dimension has parameters in the short image. -/
theorem shortIntersection_entries_mem {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hlen : length u + length v + length w <
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (P : CoordinateFlag ℂ n) (hP : P ∈ schubertIntersectionSet u v w gh) :
    matrixPairEntries (gh.1.val, gh.2.val) ∈ shortIncidenceParameterImages n := by
  obtain ⟨a, x, hau, hx⟩ := exists_cellFlag_eq_of_mem_schubertSet u hP.1
  obtain ⟨b, y, hbv, hy⟩ := exists_cellFlag_eq_of_mem_schubertSet v hP.2.1
  obtain ⟨c, z, hcw, hz⟩ := exists_cellFlag_eq_of_mem_schubertSet w hP.2.2
  have hsmall : length a + length b + length c <
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) := by
    have ha := length_le_of_strongBruhatLE hau
    have hb := length_le_of_strongBruhatLE hbv
    have hc := length_le_of_strongBruhatLE hcw
    omega
  let q : openCellIncidence a b c :=
    ⟨(P, gh), ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩⟩
  let data := (cellIncidenceCoordinatesEquiv a b c).symm q
  have hparameters : cellIncidenceParameters data = gh := by
    have h := congrArg (fun q : openCellIncidence a b c => q.val.2)
      ((cellIncidenceCoordinatesEquiv a b c).apply_symm_apply q)
    exact h
  have heval : (fun i => MvPolynomial.aeval (cellIncidenceAffineCoordinates data)
      (incidenceParameterPolynomials a b c i)) = matrixPairEntries (gh.1.val, gh.2.val) := by
    rw [aeval_incidenceParameterPolynomials, affineCellIncidenceParameters_left_inv, hparameters]
  unfold shortIncidenceParameterImages
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr
    ⟨c, Set.mem_iUnion.mpr ⟨hsmall, ?_⟩⟩⟩⟩
  exact ⟨cellIncidenceAffineCoordinates data, Set.mem_univ _, heval⟩

/-- Outside the short parameter image every under-dimensional Schubert intersection is empty. -/
theorem shortIntersection_empty {n : ℕ}
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hgh : matrixPairEntries (gh.1.val, gh.2.val) ∉ shortIncidenceParameterImages n)
    (u v w : Equiv.Perm (Fin n))
    (hlen : length u + length v + length w <
      2 * length (Fin.revPerm : Equiv.Perm (Fin n))) :
    schubertIntersectionSet u v w gh = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro P hP
  exact hgh (shortIntersection_entries_mem u v w hlen gh P hP)

/-- A balanced intersection avoiding all short images lies in all three open Schubert cells. -/
theorem balancedIntersection_mem_open {n : ℕ}
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hgh : matrixPairEntries (gh.1.val, gh.2.val) ∉ shortIncidenceParameterImages n)
    (u v w : Equiv.Perm (Fin n))
    (hb : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (P : CoordinateFlag ℂ n) (hP : P ∈ schubertIntersectionSet u v w gh) :
    (P, gh) ∈ openCellIncidence u v w := by
  obtain ⟨a, x, hau, hx⟩ := exists_cellFlag_eq_of_mem_schubertSet u hP.1
  obtain ⟨b, y, hbv, hy⟩ := exists_cellFlag_eq_of_mem_schubertSet v hP.2.1
  obtain ⟨c, z, hcw, hz⟩ := exists_cellFlag_eq_of_mem_schubertSet w hP.2.2
  have hcell : (P, gh) ∈ openCellIncidence a b c := ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
  have hlarge : 2 * length (Fin.revPerm : Equiv.Perm (Fin n)) ≤ length a + length b + length c := by
    by_contra hlt
    exact hgh (shortIntersection_entries_mem a b c (lt_of_not_ge hlt) gh P
      (openCellIncidence_subset_incidence a b c hcell))
  have ha := length_le_of_strongBruhatLE hau
  have hb' := length_le_of_strongBruhatLE hbv
  have hc := length_le_of_strongBruhatLE hcw
  have hea : a = u := eq_of_strongBruhatLE_of_length_eq hau (by omega)
  have heb : b = v := eq_of_strongBruhatLE_of_length_eq hbv (by omega)
  have hec : c = w := eq_of_strongBruhatLE_of_length_eq hcw (by omega)
  simpa only [hea, heb, hec] using hcell

/-- Every nonempty polynomial parameter open contains a pair avoiding all short intersections. -/
theorem exists_parameterOpen_avoids_short {n : ℕ} {p : MvPolynomial (MatrixPairIndex n) ℂ}
    (hp : p ≠ 0) :
    ∃ gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ,
      gh ∈ polynomialParameterOpen p ∧
        matrixPairEntries (gh.1.val, gh.2.val) ∉ shortIncidenceParameterImages n := by
  let f := p * matrixPairDeterminantPolynomial n
  let S := {x : MatrixPairIndex n → ℂ | MvPolynomial.aeval x f ≠ 0}
  have hf : f ≠ 0 := mul_ne_zero hp (matrixPairDeterminantPolynomial_ne_zero n)
  have hopen : IsOpen S := by
    change IsOpen ((fun x : MatrixPairIndex n → ℂ => MvPolynomial.eval x f) ⁻¹'
      {y : ℂ | y ≠ 0})
    exact isOpen_ne.preimage (MvPolynomial.continuous_eval f)
  have hnonempty : S.Nonempty := by
    simpa only [S, MvPolynomial.aeval_eq_eval] using
      (isPathConnected_nonzeroLocus hf).nonempty
  have hnot : ¬ S ⊆ shortIncidenceParameterImages n := by
    intro hsub
    have hpos := hopen.measure_pos volume hnonempty
    exact hpos.ne' (measure_mono_null hsub (volume_shortIncidenceParameterImages n))
  obtain ⟨x, hx, hxnot⟩ := Set.not_subset.mp hnot
  have hproduct : MvPolynomial.aeval x p *
      MvPolynomial.aeval x (matrixPairDeterminantPolynomial n) ≠ 0 := by
    change MvPolynomial.aeval x f ≠ 0 at hx
    simpa only [f, map_mul] using hx
  have hxD : x ∈ invertiblePairEntryDomain n := by
    have hd := (mul_ne_zero_iff.mp hproduct).2
    rw [aeval_matrixPairDeterminantPolynomial] at hd
    exact mul_ne_zero_iff.mp hd
  let gh := (generalLinearPairCoordinatesHomeomorph n).symm ⟨x, hxD⟩
  have hentries : matrixPairEntries (gh.1.val, gh.2.val) = x :=
    congrArg Subtype.val ((generalLinearPairCoordinatesHomeomorph n).apply_symm_apply ⟨x, hxD⟩)
  refine ⟨gh, ?_, ?_⟩
  · change MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) p ≠ 0
    rw [hentries]
    exact (mul_ne_zero_iff.mp hproduct).1
  · rw [hentries]
    exact hxnot

end SchubertIntersections
