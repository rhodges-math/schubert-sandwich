import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.SparseProducts.ThomRoute
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadProjection
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.CompactSignFrame

/-! # Exact flags in a recovered chart table -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

variable {m n d capacity : ℕ}

/-- Each chart row uses the compact sign profile format in derivative-first order. -/
def samplingRecoveredRowStart (m n d row : ℕ) : ℕ :=
  row * (1 + 2 * (samplingSparseTestOrdinal m n d).size)

/-- Read the activity bit at the start of a recovered chart row. -/
def samplingRecoveredRowActive (m n d : ℕ) (read : ℕ → Bool) (row : ℕ) : Bool :=
  read (samplingRecoveredRowStart m n d row)

/-- Decode the sign of a selected root test from the packed row. -/
def samplingRecoveredRowSign (read : ℕ → Bool) (row : ℕ) (test : SamplingRootTest m n d) :
    SignType :=
  let start := samplingRecoveredRowStart m n d row
  let column := ((samplingSparseTestOrdinal m n d).index test).val
  if read (sturmProjectionSignAddress start column 1) then .zero
  else if read (sturmProjectionSignAddress start column 0) then .pos
  else .neg

/-- Only an occupied row whose denominator is nonzero represents an affine sample. -/
def samplingRecoveredRowUsable (m n d : ℕ) (read : ℕ → Bool) (row : ℕ) : Bool :=
  let start := samplingRecoveredRowStart m n d row
  let target : SamplingRootTest m n d := .inr (some none)
  let column := ((samplingSparseTestOrdinal m n d).index target).val
  read start && !read (sturmProjectionSignAddress start column 1)

/-- Evaluate the selected chart root-test polynomial at the root and take its sign. -/
noncomputable def samplingRecoveredRootSigns (g : Fin m → MvPolynomial (Fin n) ℝ)
    (s : SamplingShape m n d) (x : ℝ) (test : SamplingRootTest m n d) : SignType :=
  SignType.sign ((samplingRootTestPolynomial g s test).eval x)

/-- At a represented root the read contains the two exact flags of each test. -/
def SamplingRecoveredRootFlags (g : Fin m → MvPolynomial (Fin n) ℝ)
    (s : SamplingShape m n d) (x : ℝ) (read : ℕ → Bool) (row : ℕ) : Prop :=
  ∀ test : SamplingRootTest m n d,
    SturmProjectionSignAt read (samplingRecoveredRowStart m n d row)
      ((samplingSparseTestOrdinal m n d).index test).val (samplingRecoveredRootSigns g s x test)

/-- Physical recovery enumerates the realized full profiles. Several occupied slots may name the
same root. -/
structure SamplingRecoveredRows (g : Fin m → MvPolynomial (Fin n) ℝ)
    (s : SamplingShape m n d) (capacity : ℕ) (read : ℕ → Bool) : Prop where
  sound (row : Fin capacity) (h : samplingRecoveredRowActive m n d read row.val = true) :
    ∃ x : (sampleParameterPolynomial g s).roots.toFinset, SamplingRecoveredRootFlags g s
      x.val read row.val
  complete (x : (sampleParameterPolynomial g s).roots.toFinset) :
    ∃ row : Fin capacity, samplingRecoveredRowActive m n d read row.val = true ∧
      SamplingRecoveredRootFlags g s x.val read row.val

/-- A row meeting the root-flag specification decodes each test sign exactly. -/
theorem SamplingRecoveredRootFlags.sign {g : Fin m → MvPolynomial (Fin n) ℝ}
    {s : SamplingShape m n d} {x : ℝ} {read : ℕ → Bool} {row : ℕ}
    (h : SamplingRecoveredRootFlags g s x read row) (test : SamplingRootTest m n d) :
    samplingRecoveredRowSign read row test = samplingRecoveredRootSigns g s x test := by
  have ht := h test
  dsimp only [samplingRecoveredRowSign]
  rw [ht.1, ht.2]
  cases samplingRecoveredRootSigns g s x test <;> rfl

/-- A recovered row is usable exactly when it is active and the chart denominator is nonzero at its
root. -/
theorem SamplingRecoveredRootFlags.usable_iff {g : Fin m → MvPolynomial (Fin n) ℝ}
    {s : SamplingShape m n d} {x : ℝ} {read : ℕ → Bool} {row : ℕ}
    (h : SamplingRecoveredRootFlags g s x read row) :
    samplingRecoveredRowUsable m n d read row = true ↔
      samplingRecoveredRowActive m n d read row = true ∧
        (sampleChartCoordinates g s none).eval x ≠ 0 := by
  have hz := (h (.inr (some none))).2
  dsimp only [samplingRecoveredRowUsable, samplingRecoveredRowActive]
  rw [hz, Bool.and_eq_true]
  change (_ ∧ !decide (SignType.sign ((sampleChartCoordinates g s none).eval x) = 0) = true) ↔ _
  simp

/-- The named root's derivative read is exactly its stored Thom prefix. -/
theorem SamplingRecoveredRootFlags.thom {g : Fin m → MvPolynomial (Fin n) ℝ}
    (r : UsableChartRoot g d) {read : ℕ → Bool} {row : ℕ}
    (h : SamplingRecoveredRootFlags g r.1 r.2.val read row)
    (j : Fin (sampleFactorBound n d + 1)) :
    samplingRecoveredRowSign (m := m) (n := n) (d := d) read row (.inl j) = (r.name g).2 j :=
  (h.sign (.inl j)).trans (samplingRootTest_thom g r j)

/-- Read the original or appended test directly at the affine point of a usable named root. -/
theorem SamplingRecoveredRootFlags.input {g : Fin m → MvPolynomial (Fin n) ℝ}
    (r : UsableChartRoot g d) {read : ℕ → Bool} {row : ℕ}
    (h : SamplingRecoveredRootFlags g r.1 r.2.val read row)
    (he : Even d) (hG : ∀ i, (g i).totalDegree ≤ d) (i : Fin m) :
    samplingRecoveredRowSign (m := m) (n := n) (d := d) read row (.inr (some (some i))) =
      SignType.sign (aeval (r.point g) (g i)) :=
  (h.sign (.inr (some (some i)))).trans (samplingRootTest_input_sign g r he hG i)

/-- Transfer the existing compact sign encoding and its realized row list to a chart read
contract. -/
theorem SamplingRecoveredRows.of_packed {g : Fin m → MvPolynomial (Fin n) ℝ}
    {s : SamplingShape m n d} {read : ℕ → Bool}
    {rows : List (Fin (samplingSparseTestOrdinal m n d).size → SignType)}
    (hSize : rows.length ≤ capacity)
    (hRows : ∀ p, p ∈ rows ↔ ∃ x : (sampleParameterPolynomial g s).roots.toFinset,
      p = fun j => samplingRecoveredRootSigns g s x.val ((samplingSparseTestOrdinal m n
        d).index.symm j))
    (hRead : ∀ (r : Fin capacity) (b : Fin (1 + 2 * (samplingSparseTestOrdinal m n d).size)),
      read (r.val * (1 + 2 * (samplingSparseTestOrdinal m n d).size) + b.val) =
        ((rows[r.val]?).map (fun p => qeRetainedRowBits p b)).getD false) :
    SamplingRecoveredRows g s capacity read := by
  let O := samplingSparseTestOrdinal m n d
  obtain ⟨hActive, hFlags⟩ := qePackedSignRows_flags hRead
  constructor
  · intro slot ha
    have has : (rows[slot.val]?).isSome = true := (hActive slot).symm.trans ha
    cases hs : rows[slot.val]? with
    | none => simp [hs] at has
    | some p =>
      obtain ⟨x, rfl⟩ := (hRows p).mp (List.mem_of_getElem? hs)
      refine ⟨x, fun test => ?_⟩
      simpa only [SturmProjectionSignAt, samplingRecoveredRowStart, sturmProjectionSignAddress,
        O, Equiv.symm_apply_apply, Nat.add_assoc] using hFlags slot (O.index test) _ hs
  · intro x
    let p := fun j => samplingRecoveredRootSigns g s x.val (O.index.symm j)
    have hp := (hRows p).mpr ⟨x, rfl⟩
    obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hp
    let slot : Fin capacity := ⟨j, hj.trans_le hSize⟩
    have hslot : rows[slot.val]? = some p := List.getElem?_eq_some_iff.mpr ⟨hj, hpj⟩
    refine ⟨slot, (hActive slot).trans (by rw [hslot]; rfl), fun test => ?_⟩
    simpa only [SturmProjectionSignAt, samplingRecoveredRowStart, sturmProjectionSignAddress, O, p,
      Equiv.symm_apply_apply, Nat.add_assoc] using hFlags slot (O.index test) p hslot

end RelativizedClasses
