import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Rows
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.CompressedSignTable

/-! # Use the exact compressed chart table and the empty-parameter guard -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Polynomial

variable {m n d capacity : ℕ}

/-- A chart's compressed rows fit the same cap as its real roots. -/
theorem samplingCompressedChartSize_le {g : Fin m → MvPolynomial (Fin n) ℝ}
    {s : SamplingShape m n d}
    (T : CompressedSignTable (fun x : (sampleParameterPolynomial g s).roots.toFinset =>
      fun j => samplingRecoveredRootSigns g s x.val ((samplingSparseTestOrdinal m n
        d).index.symm j))) :
    T.size ≤ sampleFactorBound n d := by
  refine T.size_le.trans ?_
  rw [Fintype.card_coe]
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (sampleParameterPolynomial_degree_le g s))

/-- Read a chart whose exact sparse sign compression has already been established. -/
theorem SamplingRecoveredRows.of_compressed {g : Fin m → MvPolynomial (Fin n) ℝ}
    {s : SamplingShape m n d} {read : ℕ → Bool}
    (T : CompressedSignTable (fun x : (sampleParameterPolynomial g s).roots.toFinset =>
      fun j => samplingRecoveredRootSigns g s x.val ((samplingSparseTestOrdinal m n
        d).index.symm j)))
    (hSize : T.size ≤ capacity)
    (hRead : ∀ (r : Fin capacity) (b : Fin (1 + 2 * (samplingSparseTestOrdinal m n d).size)),
      read (r.val * (1 + 2 * (samplingSparseTestOrdinal m n d).size) + b.val) =
        if hi : r.val < T.size then qeRetainedRowBits (T.pattern ⟨r.val, hi⟩) b else false) :
    SamplingRecoveredRows g s capacity read := by
  apply SamplingRecoveredRows.of_packed (rows := List.ofFn T.pattern)
  · simpa only [List.length_ofFn] using hSize
  · intro pattern
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨x, rfl⟩ := T.label_surjective j
      exact ⟨x, T.label_spec x⟩
    · rintro ⟨x, rfl⟩
      exact ⟨T.label x, T.label_spec x⟩
  · intro r b
    rw [List.getElem?_ofFn]
    by_cases hr : r.val < T.size
    · rw [dite_eq_left hr]
      exact (hRead r b).trans (dite_eq_left hr)
    · rw [dite_eq_right hr]
      exact (hRead r b).trans (dite_eq_right hr)

end RelativizedClasses
